import LJLocal.GibbsConf

/-!
# Gibbs states: the second moment of the number of points in a square

This replaces Ruelle's bounds for the correlation functions.  The number `N_0` of points in a small
square satisfies `N_0² ≤ 1 + ∑ ψ_r N_r² / (2 ∑ ψ_r)` except on an event which the repulsion makes
negligible; by translation invariance this bounds `E N_0²`, once it is known to be finite.
Finiteness on the translation invariant events `{t ≤ k}`, `t` a spatial mean of the number of
pairs, follows from the definition of tempered configurations.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

variable {P : Measure Config} {β μ : ℝ}

/-! ### Elementary facts -/

lemma ennreal_two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · rw [ha]; simp
  by_cases hb : b = ⊤
  · rw [hb]; simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  have h : (2 : NNReal) * (a * b) ≤ a ^ 2 + b ^ 2 := by
    have := two_mul_le_add_sq a b
    rwa [mul_assoc] at this
  exact_mod_cast h

lemma ennreal_mul_le (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  refine le_trans ?_ (ennreal_two_mul_le a b)
  rw [two_mul]; exact le_self_add

lemma mem_grid {s : ℝ} (hs : 0 < s) (y : Plane) :
    y ∈ square (s • intPt (⌊y 0 / s⌋, ⌊y 1 / s⌋)) s := by
  have key : ∀ u : ℝ, s * (⌊u / s⌋ : ℝ) ≤ u ∧ u < s * (⌊u / s⌋ : ℝ) + s := by
    intro u
    have h1 := Int.floor_le (u / s)
    have h2 := Int.lt_floor_add_one (u / s)
    rw [le_div_iff₀ hs] at h1
    rw [div_lt_iff₀ hs] at h2
    constructor <;> linarith
  intro i
  fin_cases i
  · simpa [intPt] using key (y 0)
  · simpa [intPt] using key (y 1)

lemma iUnion_grid {s : ℝ} (hs : 0 < s) : ⋃ r : ℤ × ℤ, square (s • intPt r) s = univ :=
  eq_univ_of_forall fun y => mem_iUnion.mpr ⟨_, mem_grid hs y⟩

/-- Integrals are at most the sums over a grid. -/
lemma lintegral_le_grid (m : Measure Plane) {s : ℝ} (hs : 0 < s) {f : Plane → ℝ≥0∞}
    {c : ℤ × ℤ → ℝ≥0∞} (h : ∀ r, ∀ y ∈ square (s • intPt r) s, f y ≤ c r) :
    ∫⁻ y, f y ∂m ≤ ∑' r, c r * m (square (s • intPt r) s) := by
  calc ∫⁻ y, f y ∂m = ∫⁻ y in ⋃ r : ℤ × ℤ, square (s • intPt r) s, f y ∂m := by
        rw [iUnion_grid hs, Measure.restrict_univ]
    _ ≤ ∑' r, ∫⁻ y in square (s • intPt r) s, f y ∂m := lintegral_iUnion_le _ _
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        rw [← setLIntegral_const]
        exact setLIntegral_mono measurable_const (h r)

/-- The decay function `(1 + |v|²)⁻²`. -/
noncomputable def dec (v : Plane) : ℝ := ((1 + ‖v‖ ^ 2) ^ 2)⁻¹

lemma dec_pos (v : Plane) : 0 < dec v := by unfold dec; positivity

lemma dec_neg (v : Plane) : dec (-v) = dec v := by unfold dec; rw [norm_neg]

lemma dec_sub_comm (u v : Plane) : dec (u - v) = dec (v - u) := by
  unfold dec; rw [norm_sub_rev]

lemma continuous_dec : Continuous dec := by
  unfold dec
  exact ((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀ fun v =>
    (show ((1 + ‖v‖ ^ 2) ^ 2 : ℝ) ≠ 0 by positivity)

lemma measurable_dec : Measurable dec := continuous_dec.measurable

lemma dec_le_one (v : Plane) : dec v ≤ 1 := by
  unfold dec
  refine inv_le_one_of_one_le₀ ?_
  nlinarith [sq_nonneg ‖v‖, sq_nonneg (‖v‖ ^ 2)]

/-- Vectors which differ by at most `1`. -/
lemma dec_near {u v : Plane} (h : ‖u - v‖ ≤ 1) : dec u ≤ 9 * dec v := by
  unfold dec
  have h1 : ‖v‖ ≤ ‖u‖ + 1 := by
    have := norm_sub_le u (u - v)
    rw [sub_sub_cancel] at this
    linarith
  have h2 : 1 + ‖v‖ ^ 2 ≤ 3 * (1 + ‖u‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖u‖ - 1)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma norm_intPt_sq (r : ℤ × ℤ) : ‖intPt r‖ ^ 2 = (r.1 : ℝ) ^ 2 + (r.2 : ℝ) ^ 2 := by
  rw [norm_sq_coord]; simp [intPt]

lemma summable_dec_int : Summable fun r : ℤ × ℤ => dec (intPt r) := by
  have h1 : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_one_div_int_pow.mpr one_lt_two).add
        (summable_of_finite_support (f := fun n : ℤ => if n = 0 then (1 : ℝ) else 0)
          ((Set.finite_singleton 0).subset fun n hn => by
            by_contra hne; exact hn (if_neg hne))))
    by_cases hn : n = 0
    · rw [hn]; norm_num
    · rw [if_neg hn, add_zero, one_div]
      have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      exact inv_anti₀ this (by linarith)
  refine Summable.of_nonneg_of_le (fun r => (dec_pos _).le) (fun r => ?_)
    (h1.mul_of_nonneg h1 (fun n => by positivity) (fun n => by positivity))
  unfold dec
  rw [norm_intPt_sq, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [sq_nonneg (r.1 : ℝ), sq_nonneg (r.2 : ℝ), mul_nonneg (sq_nonneg (r.1 : ℝ))
    (sq_nonneg (r.2 : ℝ)), sq_nonneg ((r.1 : ℝ) ^ 2), sq_nonneg ((r.2 : ℝ) ^ 2)]

lemma dec_smul_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (v : Plane) :
    dec (s • v) ≤ (s ^ 4)⁻¹ * dec v := by
  unfold dec
  rw [← mul_inv, norm_smul, Real.norm_of_nonneg hs.le]
  refine inv_anti₀ (by positivity) ?_
  have h1 : s ^ 2 * (1 + ‖v‖ ^ 2) ≤ 1 + (s * ‖v‖) ^ 2 := by
    have : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  calc s ^ 4 * (1 + ‖v‖ ^ 2) ^ 2 = (s ^ 2 * (1 + ‖v‖ ^ 2)) ^ 2 := by ring
    _ ≤ _ := h2

lemma summable_dec_grid {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Summable fun r : ℤ × ℤ => dec (s • intPt r) :=
  Summable.of_nonneg_of_le (fun _ => (dec_pos _).le) (fun r => dec_smul_le hs hs1 (intPt r))
    (summable_dec_int.mul_left _)

lemma V_ge (v : ℝ) (hv : 0 ≤ v) : -(16 * ((1 + v ^ 2) ^ 2)⁻¹) ≤ V v := by
  rcases hv.eq_or_lt with rfl | hv
  · rw [V_zero]; norm_num
  have e : V v = ((v ^ 6)⁻¹ - 1) ^ 2 - 1 := by
    unfold V; rw [show v ^ 12 = (v ^ 6) ^ 2 by ring, ← inv_pow]; ring
  have h3 : (1 + v ^ 2) ^ 2 ≤ (1 + v ^ 2) ^ 3 :=
    pow_le_pow_right₀ (by nlinarith [sq_nonneg v]) (by norm_num)
  rcases le_total v 1 with h | h
  · have h1 : (1 + v ^ 2) ^ 2 ≤ 4 := by
      have : v ^ 2 ≤ 1 := pow_le_one₀ hv.le h
      nlinarith [sq_nonneg v]
    have h2 : (1 : ℝ) / 4 ≤ ((1 + v ^ 2) ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) h1
    rw [e]; nlinarith [sq_nonneg ((v ^ 6)⁻¹ - 1)]
  · have h1 : (1 + v ^ 2) ^ 3 ≤ 8 * v ^ 6 := by
      have h4 : 1 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith
      calc (1 + v ^ 2) ^ 3 ≤ (2 * v ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
        _ = _ := by ring
    have h5 : (v ^ 6)⁻¹ ≤ 8 * ((1 + v ^ 2) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      linarith
    have h6 : 0 ≤ (v ^ 12)⁻¹ := by positivity
    unfold V
    linarith

/-! ### Pairs at distance at most one -/

/-- The number of points at distance at most `1` from `x`. -/
noncomputable def Dg (S : Config) (x : Plane) : ℝ≥0∞ := S.meas (Metric.closedBall x 1)

lemma measurable_Dg : Measurable (Function.uncurry Dg) := by
  refine Config.measurable_meas_set (c := Prod.fst) (B := fun p => Metric.closedBall p.2 1)
    measurable_fst ?_
  exact measurableSet_le (measurable_snd.dist (measurable_snd.comp measurable_fst))
    measurable_const

lemma Dg_shift (S : Config) (z x : Plane) : Dg (S.shift z) (x + z) = Dg S x := by
  unfold Dg
  rw [S.meas_shift_set measurableSet_closedBall]
  congr 1; ext y
  rw [mem_ofPred_eq, Metric.mem_closedBall, Metric.mem_closedBall, dist_add_right]

lemma Dg_lt_top (S : Config) (x : Plane) : Dg S x < ⊤ := by
  refine S.meas_lt_top_of_bdd (r := ‖x‖ + 1) fun y hy => ?_
  rw [mem_closedBall_iff_norm] at hy
  rw [mem_closedBall_zero_iff]
  have := norm_le_norm_add_norm_sub' y x
  linarith

/-- The number of such pairs starting in the disc of radius `l`. -/
noncomputable def pairN (l : ℝ) (S : Config) : ℝ≥0∞ :=
  ∫⁻ x in Metric.closedBall 0 l, Dg S x ∂S.meas

lemma measurable_pairN (l : ℝ) : Measurable (pairN l) :=
  Config.measurable_setLIntegral measurable_id measurable_Dg measurableSet_closedBall

/-- The spatial mean of the number of pairs. -/
noncomputable def tmean (S : Config) : ℝ≥0∞ :=
  limsup (fun l : ℕ => pairN (l + 1) S / ((l : ℝ≥0∞) + 1) ^ 2) atTop

lemma measurable_tmean : Measurable tmean :=
  Measurable.limsup fun l => (measurable_pairN _).div_const _

lemma pairN_shift (S : Config) (z : Plane) {l m : ℝ} (h : ‖z‖ ≤ m) :
    pairN l (S.shift z) ≤ pairN (l + m) S := by
  unfold pairN
  rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_indicator measurableSet_closedBall,
    S.meas_shift]
  refine lintegral_mono fun x => ?_
  by_cases hx : x + z ∈ Metric.closedBall (0 : Plane) l
  · rw [indicator_of_mem hx, indicator_of_mem, Dg_shift]
    rw [mem_closedBall_zero_iff] at hx ⊢
    have := norm_sub_le (x + z) z
    rw [add_sub_cancel_right] at this
    linarith
  · rw [indicator_of_notMem hx]; exact zero_le

lemma tmean_shift_le (S : Config) (z : Plane) : tmean (S.shift z) ≤ tmean S := by
  obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
  have key : ∀ j : ℕ, tmean (S.shift z) ≤ (1 + ((j : ℝ≥0∞) + 1)⁻¹) * tmean S := by
    intro j
    have hc : (1 + ((j : ℝ≥0∞) + 1)⁻¹) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (by simp)⟩
    unfold tmean
    rw [← ENNReal.limsup_const_mul_of_ne_top hc,
      ← limsup_nat_add (fun l : ℕ => (1 + ((j : ℝ≥0∞) + 1)⁻¹) *
        (pairN (l + 1) S / ((l : ℝ≥0∞) + 1) ^ 2)) m]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (3 * (m + 1) ^ 2 * (j + 1))] with l hl
    have h1 : pairN (l + 1) (S.shift z) ≤ pairN (((l + m : ℕ) : ℝ) + 1) S := by
      refine (pairN_shift S z hm).trans (le_of_eq ?_)
      congr 1; push_cast; ring
    have h2 : (((l + m : ℕ) : ℝ≥0∞) + 1) ^ 2 ≤
        (1 + ((j : ℝ≥0∞) + 1)⁻¹) * ((l : ℝ≥0∞) + 1) ^ 2 := by
      have hr : (((l + m : ℕ) : ℝ) + 1) ^ 2 ≤ (1 + ((j : ℝ) + 1)⁻¹) * ((l : ℝ) + 1) ^ 2 := by
        have hl' : 3 * ((m : ℝ) + 1) ^ 2 * (j + 1) ≤ l := by exact_mod_cast hl
        have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
        rw [add_mul, one_mul, inv_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ hj]
        push_cast
        have e : ((l : ℝ) + m + 1) ^ 2 - (l + 1) ^ 2 = 2 * m * (l + 1) + m ^ 2 := by ring
        rw [e]
        have h3 : 2 * (m : ℝ) * (l + 1) + m ^ 2 ≤ 3 * (m + 1) ^ 2 * (l + 1) := by nlinarith
        have h4 := mul_le_mul_of_nonneg_right h3 hj.le
        nlinarith
      have h5 := ENNReal.ofReal_le_ofReal hr
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h5
      exact h5
    have hp : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ^ 2 ≠ 0 ∧ ((n : ℝ≥0∞) + 1) ^ 2 ≠ ⊤ := fun n =>
      ⟨pow_ne_zero _ (by simp), ENNReal.pow_ne_top (by simp)⟩
    rw [ENNReal.div_le_iff (hp l).1 (hp l).2]
    refine h1.trans ?_
    set A := pairN (((l + m : ℕ) : ℝ) + 1) S with hA
    set c := (1 + ((j : ℝ≥0∞) + 1)⁻¹) with hcd
    set u := (((l + m : ℕ) : ℝ≥0∞) + 1) ^ 2 with hu
    have hu0 := hp (l + m)
    calc A = A / u * u := (ENNReal.div_mul_cancel hu0.1 hu0.2).symm
      _ ≤ A / u * (c * ((l : ℝ≥0∞) + 1) ^ 2) := mul_le_mul_right h2 _
      _ = c * (A / u) * ((l : ℝ≥0∞) + 1) ^ 2 := by ring
  -- the limit `j → ∞`
  have hlim : Tendsto (fun j : ℕ => (1 + ((j : ℝ≥0∞) + 1)⁻¹) * tmean S) atTop
      (nhds ((1 + 0) * tmean S)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
    refine tendsto_const_nhds.add ?_
    have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (n : ℝ≥0∞)⁻¹) 1).mpr
      ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  rw [add_zero, one_mul] at hlim
  exact ge_of_tendsto' hlim key

lemma tmean_shift (S : Config) (z : Plane) : tmean (S.shift z) = tmean S := by
  refine le_antisymm (tmean_shift_le S z) ?_
  have := tmean_shift_le (S.shift z) (-z)
  rwa [S.shift_shift, add_neg_cancel, S.shift_zero] at this

/-- Tempered configurations have finite `tmean`. -/
lemma tmean_lt_top {S : Config} (h : Tempered S) : tmean S < ⊤ := by
  obtain ⟨C, hC⟩ := h
  set N : ℤ × ℤ → ℝ≥0∞ := fun r => S.meas (square (intPt r) 1) with hN
  have hone : ∀ r, square (intPt r) 1 = square ((1 : ℝ) • intPt r) 1 := fun r => by rw [one_smul]
  set J : Finset (ℤ × ℤ) := Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1 with hJ
  have hJc : J.card = 9 := by decide
  set I : ℕ → Finset (ℤ × ℤ) := fun l => Finset.Icc (-(l : ℤ)) l ×ˢ Finset.Icc (-(l : ℤ)) l with hI
  -- one square
  have h1 : ∀ r, ∫⁻ x in square (intPt r) 1, Dg S x ∂S.meas ≤ ∑ j ∈ J, (N r ^ 2 + N (r + j) ^ 2) := by
    intro r
    have h2 : ∀ x ∈ square (intPt r) 1, Dg S x ≤ ∑ j ∈ J, N (r + j) := by
      intro x hx
      refine le_trans (measure_mono ?_) (measure_biUnion_finset_le J fun j => square (intPt (r + j)) 1)
      intro y hy
      rw [mem_closedBall_iff_norm] at hy
      have hy2 := mem_grid one_pos y
      rw [one_smul, div_one, div_one] at hy2
      refine mem_biUnion (x := (⌊y 0⌋ - r.1, ⌊y 1⌋ - r.2)) ?_ (by
        have : r + (⌊y 0⌋ - r.1, ⌊y 1⌋ - r.2) = (⌊y 0⌋, ⌊y 1⌋) := by ext <;> simp
        rwa [this])
      have key : ∀ (i : Fin 2) (k : ℤ), (k : ℝ) ≤ x i → x i < k + 1 → -1 ≤ ⌊y i⌋ - k ∧ ⌊y i⌋ - k ≤ 1 := by
        intro i k h3 h4
        have h5 := (abs_coord_le (y - x) i).trans hy
        have h6 : (y - x) i = y i - x i := rfl
        rw [h6, abs_le] at h5
        have h7 := Int.floor_le (y i)
        have h8 := Int.lt_floor_add_one (y i)
        constructor
        · have : (k : ℝ) < ⌊y i⌋ + 2 := by linarith [h5.1]
          have : k < ⌊y i⌋ + 2 := by exact_mod_cast this
          omega
        · have : (⌊y i⌋ : ℝ) < k + 2 := by linarith [h5.2]
          have : ⌊y i⌋ < k + 2 := by exact_mod_cast this
          omega
      have k0 := key 0 r.1 (by simpa [intPt] using (hx 0).1) (by simpa [intPt] using (hx 0).2)
      have k1 := key 1 r.2 (by simpa [intPt] using (hx 1).1) (by simpa [intPt] using (hx 1).2)
      rw [Finset.mem_coe, hJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨k0, k1⟩
    refine (setLIntegral_mono measurable_const h2).trans ?_
    rw [setLIntegral_const, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm]; exact ennreal_mul_le _ _
  -- the disc
  have h3 : ∀ l : ℕ, pairN (l + 1) S ≤ 18 * (C * (2 * ((l + 2 : ℕ) : ℝ≥0∞) + 1) ^ 2) := by
    intro l
    have hcov : Metric.closedBall (0 : Plane) (l + 1) ⊆ ⋃ r ∈ I (l + 1), square (intPt r) 1 := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      have hx2 := mem_grid one_pos x
      rw [one_smul, div_one, div_one] at hx2
      refine mem_biUnion (x := (⌊x 0⌋, ⌊x 1⌋)) ?_ hx2
      have key : ∀ i : Fin 2, -((l + 1 : ℕ) : ℤ) ≤ ⌊x i⌋ ∧ ⌊x i⌋ ≤ ((l + 1 : ℕ) : ℤ) := by
        intro i
        have h5 := abs_le.mp ((abs_coord_le x i).trans hx)
        constructor
        · refine Int.le_floor.mpr ?_; push_cast; linarith [h5.1]
        · refine Int.floor_le_iff.mpr ?_; push_cast; linarith [h5.2]
      simp only [hI, Finset.coe_product, mem_prod, Finset.coe_Icc, mem_Icc]
      exact ⟨key 0, key 1⟩
    have hsub : ∀ j ∈ J, ∑ r ∈ I (l + 1), N (r + j) ^ 2 ≤ ∑ r ∈ I (l + 2), N r ^ 2 := by
      intro j hj
      have : ∑ r ∈ I (l + 1), N (r + j) ^ 2 = ∑ r ∈ (I (l + 1)).map (Equiv.addRight j).toEmbedding, N r ^ 2 := by
        rw [Finset.sum_map]; rfl
      rw [this]
      refine Finset.sum_le_sum_of_subset fun r hr => ?_
      obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp hr
      simp only [hI, hJ, Finset.mem_product, Finset.mem_Icc] at hr' hj ⊢
      simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]
      push_cast at hr' ⊢
      omega
    have hmono : ∑ r ∈ I (l + 1), N r ^ 2 ≤ ∑ r ∈ I (l + 2), N r ^ 2 := by
      refine Finset.sum_le_sum_of_subset fun r hr => ?_
      simp only [hI, Finset.mem_product, Finset.mem_Icc] at hr ⊢
      push_cast at hr ⊢
      omega
    calc pairN (l + 1) S ≤ ∫⁻ x in ⋃ r ∈ I (l + 1), square (intPt r) 1, Dg S x ∂S.meas :=
          lintegral_mono_set hcov
      _ ≤ ∑ r ∈ I (l + 1), ∫⁻ x in square (intPt r) 1, Dg S x ∂S.meas := by
          rw [← Finset.sum_coe_sort]
          have := lintegral_iUnion_le (μ := S.meas) (fun r : I (l + 1) => square (intPt r.1) 1) (Dg S)
          rw [tsum_fintype] at this
          rwa [iUnion_subtype] at this
      _ ≤ ∑ r ∈ I (l + 1), ∑ j ∈ J, (N r ^ 2 + N (r + j) ^ 2) := Finset.sum_le_sum fun r _ => h1 r
      _ = ∑ j ∈ J, (∑ r ∈ I (l + 1), N r ^ 2 + ∑ r ∈ I (l + 1), N (r + j) ^ 2) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
      _ ≤ ∑ j ∈ J, (∑ r ∈ I (l + 2), N r ^ 2 + ∑ r ∈ I (l + 2), N r ^ 2) :=
          Finset.sum_le_sum fun j hj => add_le_add hmono (hsub j hj)
      _ = 18 * ∑ r ∈ I (l + 2), N r ^ 2 := by
          rw [Finset.sum_const, hJc, ← two_mul, nsmul_eq_mul, ← mul_assoc]; norm_num
      _ ≤ _ := mul_le_mul_right (hC (l + 2)) _
  refine lt_of_le_of_lt (b := (18 * (C * 25) : ℝ≥0∞)) ?_ (by finiteness)
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun l => ?_)
  rw [ENNReal.div_le_iff (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top (by simp))]
  refine (h3 l).trans ?_
  have h4 : (2 * ((l + 2 : ℕ) : ℝ≥0∞) + 1) ^ 2 ≤ 25 * ((l : ℝ≥0∞) + 1) ^ 2 := by
    have : (2 * (l + 2) + 1) ^ 2 ≤ 25 * (l + 1) ^ 2 :=
      (Nat.pow_le_pow_left (show 2 * (l + 2) + 1 ≤ 5 * (l + 1) by omega) 2).trans_eq (by ring)
    exact_mod_cast this
  calc 18 * (C * (2 * ((l + 2 : ℕ) : ℝ≥0∞) + 1) ^ 2) ≤ 18 * (C * (25 * ((l : ℝ≥0∞) + 1) ^ 2)) := by
        gcongr
    _ = _ := by ring

/-! ### A priori finiteness -/

/-- A set of diameter at most one contains at most `m` points with at most `m` neighbours. -/
lemma count_trunc (S : Config) {B : Set Plane} (hB : MeasurableSet B)
    (hd : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ 1) (m : ℕ) :
    ∫⁻ x in B, (if Dg S x ≤ m then Dg S x else 0) ∂S.meas ≤ (m : ℝ≥0∞) ^ 2 := by
  by_cases h : ∃ x ∈ B, Dg S x ≤ m
  · obtain ⟨x, hx, hxm⟩ := h
    have h1 : S.meas B ≤ m := by
      refine (measure_mono fun y hy => ?_).trans hxm
      rw [mem_closedBall_iff_norm]; exact hd y hy x hx
    calc ∫⁻ x in B, (if Dg S x ≤ m then Dg S x else 0) ∂S.meas
        ≤ ∫⁻ _ in B, (m : ℝ≥0∞) ∂S.meas := by
          refine lintegral_mono fun y => ?_
          dsimp only
          split_ifs with h2
          · exact h2
          · exact zero_le
      _ = m * S.meas B := by rw [setLIntegral_const]
      _ ≤ m * m := mul_le_mul_right h1 _
      _ = _ := by ring
  · push Not at h
    refine le_of_eq_of_le ?_ (zero_le)
    rw [setLIntegral_congr_fun hB (g := fun _ => 0)]
    · simp
    · intro x hx
      exact if_neg (not_le.mpr (h x hx))

/-- The truncated number of neighbours. -/
noncomputable def truncG (k m : ℕ) (S : Config) (x : Plane) : ℝ≥0∞ :=
  if tmean S ≤ k then (if Dg S x ≤ m then Dg S x else 0) else 0

lemma measurable_truncG (k m : ℕ) : Measurable (Function.uncurry (truncG k m)) := by
  have hEm : MeasurableSet {p : Config × Plane | tmean p.1 ≤ k} :=
    measurableSet_le (measurable_tmean.comp measurable_fst) measurable_const
  exact Measurable.ite hEm (Measurable.ite (measurableSet_le measurable_Dg measurable_const)
    measurable_Dg measurable_const) measurable_const

lemma measurable_truncG_right (k m : ℕ) (S : Config) : Measurable fun x => truncG k m S x :=
  show Measurable (Function.uncurry (truncG k m) ∘ Prod.mk S) from
    (measurable_truncG k m).comp measurable_prodMk_left

lemma truncG_shift (k m : ℕ) (S : Config) (z x : Plane) :
    truncG k m (S.shift z) (x + z) = truncG k m S x := by
  simp only [truncG, tmean_shift, Dg_shift]

lemma truncG_mono (k : ℕ) (S : Config) (x : Plane) : Monotone fun m => truncG k m S x := by
  intro m m' hmm
  simp only [truncG]
  by_cases h1 : tmean S ≤ k
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : Dg S x ≤ m
    · rw [if_pos h2, if_pos (h2.trans (Nat.cast_le.mpr hmm))]
    · rw [if_neg h2]; exact zero_le
  · rw [if_neg h1, if_neg h1]

lemma truncG_iSup (k : ℕ) (S : Config) (x : Plane) :
    (if tmean S ≤ k then Dg S x else 0) = ⨆ m, truncG k m S x := by
  by_cases h1 : tmean S ≤ k
  · rw [if_pos h1]
    refine le_antisymm ?_ (iSup_le fun m => ?_)
    · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (Dg_lt_top S x).ne
      refine le_trans (le_of_eq ?_) (le_iSup _ m)
      simp only [truncG]; rw [if_pos h1, if_pos hm.le]
    · simp only [truncG]; rw [if_pos h1]; split_ifs <;> simp
  · simp [truncG, h1]

lemma lintegral_truncG (P : Measure Config) (k : ℕ) :
    ∫⁻ S, ∫⁻ x in square 0 1, (if tmean S ≤ k then Dg S x else 0) ∂S.meas ∂P =
      ⨆ m, ∫⁻ S, ∫⁻ x in square 0 1, truncG k m S x ∂S.meas ∂P := by
  simp only [truncG_iSup]
  have e1 : ∀ S : Config, ∫⁻ x in square 0 1, ⨆ m, truncG k m S x ∂S.meas =
      ⨆ m, ∫⁻ x in square 0 1, truncG k m S x ∂S.meas := fun S =>
    lintegral_iSup (f := fun m x => truncG k m S x)
      (fun m => measurable_truncG_right k m S)
      fun m m' h x => truncG_mono k S x h
  simp only [e1]
  exact lintegral_iSup (f := fun m (S : Config) => ∫⁻ x in square 0 1, truncG k m S x ∂S.meas)
    (fun m => Config.measurable_setLIntegral measurable_id (measurable_truncG k m)
      (measurableSet_square 0 1))
    fun m m' h S => lintegral_mono fun x => truncG_mono k S x h

/-- The mean number of pairs on the event `{t ≤ k}` is finite. -/
theorem pair_finite (hP : Stationary P) (k : ℕ) :
    ∫⁻ S, ∫⁻ x in square 0 1, (if tmean S ≤ k then Dg S x else 0) ∂S.meas ∂P ≠ ⊤ := by
  haveI := hP.prob
  obtain ⟨g, hg⟩ : ∃ g, g = truncG k := ⟨_, rfl⟩
  have hgm : ∀ m, Measurable (Function.uncurry (g m)) := fun m => hg ▸ measurable_truncG k m
  have hgs : ∀ m S z x, g m (S.shift z) (x + z) = g m S x := fun m S z x => by
    rw [hg, truncG_shift]
  -- small squares
  have hhalf : ∀ (S : Config) (m : ℕ) (r : ℤ × ℤ),
      ∫⁻ x in square ((1 / 2 : ℝ) • intPt r) (1 / 2), g m S x ∂S.meas ≤ (m : ℝ≥0∞) ^ 2 := by
    intro S m r
    refine le_trans (lintegral_mono fun x => ?_) (count_trunc S (measurableSet_square _ _) (fun x hx y hy => ?_) m)
    · simp only [hg, truncG]; split_ifs <;> simp
    · refine (norm_le_of_coord (c := 1 / 2) fun i => ?_).trans (by norm_num)
      have e : (x - y) i = x i - y i := rfl
      rw [e, abs_le]
      constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  have hdisc : ∀ (S : Config) (m l : ℕ), ∫⁻ x in Metric.closedBall 0 ((l : ℝ) + 1), g m S x ∂S.meas ≤
      (4 * l + 5) ^ 2 * (m : ℝ≥0∞) ^ 2 := by
    intro S m l
    set I : Finset (ℤ × ℤ) := Finset.Icc (-(2 * l + 2 : ℤ)) (2 * l + 2) ×ˢ Finset.Icc (-(2 * l + 2 : ℤ)) (2 * l + 2) with hI
    have hIc : I.card = (4 * l + 5) ^ 2 := by
      rw [hI, Finset.card_product, Int.card_Icc, pow_two]
      congr 1 <;> omega
    have hcov : Metric.closedBall (0 : Plane) (l + 1) ⊆
        ⋃ r : I, square ((1 / 2 : ℝ) • intPt r.1) (1 / 2) := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      refine mem_iUnion.mpr ⟨⟨_, ?_⟩, mem_grid (by norm_num) x⟩
      have key : ∀ i : Fin 2, -(2 * l + 2 : ℤ) ≤ ⌊x i / (1 / 2)⌋ ∧ ⌊x i / (1 / 2)⌋ ≤ (2 * l + 2 : ℤ) := by
        intro i
        have h5 := abs_le.mp ((abs_coord_le x i).trans hx)
        constructor
        · refine Int.le_floor.mpr ?_; push_cast; linarith [h5.1]
        · refine Int.floor_le_iff.mpr ?_; push_cast; linarith [h5.2]
      rw [hI, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨key 0, key 1⟩
    calc _ ≤ ∫⁻ x in ⋃ r : I, square ((1 / 2 : ℝ) • intPt r.1) (1 / 2), g m S x ∂S.meas :=
          lintegral_mono_set hcov
      _ ≤ ∑' r : I, ∫⁻ x in square ((1 / 2 : ℝ) • intPt r.1) (1 / 2), g m S x ∂S.meas :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' _ : I, (m : ℝ≥0∞) ^ 2 := ENNReal.tsum_le_tsum fun r => hhalf S m r.1
      _ = _ := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hIc, nsmul_eq_mul]
          push_cast; ring
  set c : ℕ → ℝ≥0∞ := fun m => ∫⁻ S, ∫⁻ x in square 0 1, g m S x ∂S.meas ∂P with hc
  have hsqsub : square 0 1 ⊆ Metric.closedBall 0 (((1 : ℕ) : ℝ) + 1) := by
    refine (square_subset_ball_zero 1).trans (Metric.closedBall_subset_closedBall ?_)
    norm_num
  have hcfin : ∀ m, c m ≠ ⊤ := by
    intro m
    refine ne_top_of_le_ne_top (b := (4 * ((1 : ℕ) : ℝ≥0∞) + 5) ^ 2 * (m : ℝ≥0∞) ^ 2) (by finiteness) ?_
    calc c m ≤ ∫⁻ _, (4 * ((1 : ℕ) : ℝ≥0∞) + 5) ^ 2 * (m : ℝ≥0∞) ^ 2 ∂P :=
          lintegral_mono fun S => (lintegral_mono_set hsqsub).trans (hdisc S m 1)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  set v := (volume : Measure Plane) (Metric.ball (0 : Plane) 1) with hv
  have hsize : ∀ l : ℕ, ((l : ℝ≥0∞) + 1) ^ 2 ≠ 0 ∧ ((l : ℝ≥0∞) + 1) ^ 2 ≠ ⊤ := fun n =>
    ⟨pow_ne_zero _ (by simp), ENNReal.pow_ne_top (by simp)⟩
  -- reverse Fatou
  have hbound : ∀ m, c m * v ≤ k := by
    intro m
    have hmeas : ∀ l : ℕ, Measurable fun S : Config =>
        (∫⁻ x in Metric.closedBall 0 ((l : ℝ) + 1), g m S x ∂S.meas) / ((l : ℝ≥0∞) + 1) ^ 2 :=
      fun l => (Config.measurable_setLIntegral measurable_id (hgm m)
        measurableSet_closedBall).div_const _
    have hdom : ∀ l : ℕ, (fun S : Config =>
        (∫⁻ x in Metric.closedBall 0 ((l : ℝ) + 1), g m S x ∂S.meas) / ((l : ℝ≥0∞) + 1) ^ 2) ≤ᵐ[P]
          fun _ => 25 * (m : ℝ≥0∞) ^ 2 := by
      intro l
      refine Eventually.of_forall fun S => ?_
      dsimp only
      rw [ENNReal.div_le_iff (hsize l).1 (hsize l).2]
      refine (hdisc S m l).trans ?_
      have h4 : (4 * (l : ℝ≥0∞) + 5) ^ 2 ≤ 25 * ((l : ℝ≥0∞) + 1) ^ 2 := by
        have : (4 * l + 5) ^ 2 ≤ 25 * (l + 1) ^ 2 :=
          (Nat.pow_le_pow_left (show 4 * l + 5 ≤ 5 * (l + 1) by omega) 2).trans_eq (by ring)
        exact_mod_cast this
      calc _ ≤ 25 * ((l : ℝ≥0∞) + 1) ^ 2 * (m : ℝ≥0∞) ^ 2 := mul_le_mul_left h4 _
        _ = _ := by ring
    have hF := limsup_lintegral_le (fun _ => 25 * (m : ℝ≥0∞) ^ 2) hmeas hdom (by
      rw [lintegral_const, measure_univ, mul_one]; finiteness)
    have hval : ∀ l : ℕ, ∫⁻ S, (∫⁻ x in Metric.closedBall 0 ((l : ℝ) + 1), g m S x ∂S.meas) /
        ((l : ℝ≥0∞) + 1) ^ 2 ∂P = c m * v := by
      intro l
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (hsize l).1),
        campbell_eq hP (hgm m) (hgs m) (hcfin m) measurableSet_closedBall,
        volume_ball_eq (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_natCast, ← hv]
      calc c m * (((l : ℝ≥0∞) + 1) ^ 2 * v) * (((l : ℝ≥0∞) + 1) ^ 2)⁻¹
          = c m * v * (((l : ℝ≥0∞) + 1) ^ 2 * (((l : ℝ≥0∞) + 1) ^ 2)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (hsize l).1 (hsize l).2, mul_one]
    simp only [hval] at hF
    rw [limsup_const] at hF
    refine hF.trans ?_
    calc _ ≤ ∫⁻ _, (k : ℝ≥0∞) ∂P := by
          refine lintegral_mono fun S => ?_
          by_cases hS : tmean S ≤ k
          · refine le_trans (limsup_le_limsup (Eventually.of_forall fun l => ?_)) hS
            refine ENNReal.div_le_div_right (lintegral_mono fun x => ?_) _
            simp only [hg, truncG]; split_ifs <;> simp
          · refine le_trans (le_of_eq ?_) (zero_le (a := (k : ℝ≥0∞)))
            have : ∀ l : ℕ, (∫⁻ x in Metric.closedBall 0 ((l : ℝ) + 1), g m S x ∂S.meas) /
                ((l : ℝ≥0∞) + 1) ^ 2 = 0 := by
              intro l; simp [hg, truncG, hS]
            simp only [this]; exact limsup_const 0
      _ = k := by rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_truncG, ← hg]
  refine ne_top_of_le_ne_top (b := (k : ℝ≥0∞) / v) (ENNReal.div_ne_top (by simp) volume_unit_pos)
    (iSup_le fun m => ?_)
  rw [ENNReal.le_div_iff_mul_le (Or.inl volume_unit_pos) (Or.inl volume_unit_top)]
  exact hbound m

end LJ.Local
