import LJLocal.GibbsMoment

/-!
# Gibbs states: finiteness of the second moments

`second_moment`: the number of points in a small square has a finite second moment under every
translation invariant tempered Gibbs state.  `density_ne_top` and `pairs_ne_top` are the
consequences used later.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

variable {P : Measure Config} {β μ : ℝ}

/-! ### The decay of the attractive part -/

/-- The decay function `(1 + |v|²)⁻³`. -/
noncomputable def dc3 (v : Plane) : ℝ := ((1 + ‖v‖ ^ 2) ^ 3)⁻¹

lemma dc3_pos (v : Plane) : 0 < dc3 v := by unfold dc3; positivity

lemma continuous_dc3 : Continuous dc3 := by
  unfold dc3
  exact ((continuous_const.add (continuous_norm.pow 2)).pow 3).inv₀ fun v =>
    (show ((1 + ‖v‖ ^ 2) ^ 3 : ℝ) ≠ 0 by positivity)

lemma measurable_dc3 : Measurable dc3 := continuous_dc3.measurable

lemma dc3_eq (v : Plane) : dc3 v = (1 + ‖v‖ ^ 2)⁻¹ * dec v := by
  unfold dc3 dec; rw [← mul_inv]; congr 1; ring

lemma dc3_le_dec (v : Plane) : dc3 v ≤ dec v := by
  rw [dc3_eq]
  exact mul_le_of_le_one_left (dec_pos v).le (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖v‖]))

lemma dc3_neg (v : Plane) : dc3 (-v) = dc3 v := by unfold dc3; rw [norm_neg]

lemma V_ge3 (v : Plane) : -(16 * dc3 v) ≤ V ‖v‖ := by
  unfold dc3
  have hv := norm_nonneg v
  set r := ‖v‖ with hr
  rcases hv.eq_or_lt with h0 | hv
  · rw [← h0, V_zero]; norm_num
  have e : V r = ((r ^ 6)⁻¹ - 1) ^ 2 - 1 := by
    unfold V; rw [show r ^ 12 = (r ^ 6) ^ 2 by ring, ← inv_pow]; ring
  rcases le_total r 1 with h | h
  · have h1 : (1 + r ^ 2) ^ 3 ≤ 8 := by
      have : r ^ 2 ≤ 1 := pow_le_one₀ hv.le h
      calc (1 + r ^ 2) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 := by norm_num
    have h2 : (1 : ℝ) / 8 ≤ ((1 + r ^ 2) ^ 3)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) h1
    rw [e]; nlinarith [sq_nonneg ((r ^ 6)⁻¹ - 1)]
  · have h1 : (1 + r ^ 2) ^ 3 ≤ 8 * r ^ 6 := by
      have h4 : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
      calc (1 + r ^ 2) ^ 3 ≤ (2 * r ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
        _ = _ := by ring
    have h5 : (r ^ 6)⁻¹ ≤ 8 * ((1 + r ^ 2) ^ 3)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      linarith
    have h6 : 0 ≤ (r ^ 12)⁻¹ := by positivity
    unfold V
    linarith

/-- The attraction of `x` by the points of `ξ` is at most this. -/
noncomputable def nbr (ξ : Config) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (16 * dc3 (x - y)) ∂ξ.meas

lemma measurable_nbr : Measurable (Function.uncurry nbr) := by
  refine Config.measurable_lintegral (α := Config × Plane) (c := Prod.fst)
    (f := fun p y => ENNReal.ofReal (16 * dc3 (p.2 - y))) measurable_fst ?_
  exact ((measurable_dc3.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).const_mul
    16).ennreal_ofReal

lemma inter_ge {ξ : Config} {x : Plane} (h : nbr ξ x ≠ ⊤) :
    -(nbr ξ x).toReal ≤ ∑' y : ξ.1, V (dist x y.1) := by
  unfold nbr at h ⊢
  rw [ξ.lintegral_meas] at h ⊢
  have hn : ∀ y : ξ.1, 0 ≤ 16 * dc3 (x - y) := fun y => by have := dc3_pos (x - y); linarith
  have hs : Summable fun y : ξ.1 => 16 * dc3 (x - y) :=
    (ENNReal.summable_toReal h).congr fun y => ENNReal.toReal_ofReal (hn y)
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    tsum_congr fun y : ξ.1 => ENNReal.toReal_ofReal (hn y), ← tsum_neg]
  by_cases hV : Summable fun y : ξ.1 => V (dist x y.1)
  · refine hs.neg.tsum_le_tsum (fun y => ?_) hV
    rw [dist_eq_norm]; exact V_ge3 _
  · rw [tsum_eq_zero_of_not_summable hV, tsum_neg, neg_nonpos]
    exact tsum_nonneg hn

lemma outer_ge {n : ℕ} {x : Fin n → Plane} {ξ : Config} (h : ∑ i, nbr ξ (x i) ≠ ⊤) :
    -(∑ i, nbr ξ (x i)).toReal ≤ outer x ξ := by
  have h1 : ∀ i, nbr ξ (x i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top h (Finset.single_le_sum (f := fun i => nbr ξ (x i))
      (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [ENNReal.toReal_sum fun i _ => h1 i, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => inter_ge (h1 i)

/-! ### The grid of small squares -/

/-- Weights of the grid squares. -/
noncomputable def psi (s : ℝ) (r : ℤ × ℤ) : ℝ≥0∞ := ENNReal.ofReal (dec (s • intPt r))

/-- Numbers of points in the grid squares. -/
noncomputable def gridN (s : ℝ) (S : Config) (r : ℤ × ℤ) : ℝ≥0∞ :=
  S.meas (square (s • intPt r) s)

lemma measurable_gridN (s : ℝ) (r : ℤ × ℤ) : Measurable fun S : Config => gridN s S r :=
  Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))

lemma gridN_lt_top (s : ℝ) (S : Config) (r : ℤ × ℤ) : gridN s S r < ⊤ := by
  refine S.meas_lt_top_of_bdd (r := ‖s • intPt r‖ + 2 * s) fun x hx => ?_
  have h := square_subset_ball _ _ hx
  rw [mem_closedBall_iff_norm] at h
  rw [mem_closedBall_zero_iff]
  have := norm_le_norm_add_norm_sub' x (s • intPt r)
  linarith

lemma gridN_out_le (s : ℝ) (S : Config) {Λ : Set Plane} (hΛ : MeasurableSet Λ) (r : ℤ × ℤ) :
    gridN s (S.out Λ) r ≤ gridN s S r := by
  unfold gridN
  rw [S.meas_out hΛ]
  exact Measure.restrict_apply_le _ _

lemma intPt_zero : intPt 0 = 0 := by
  ext i; fin_cases i <;> simp [intPt]

lemma gridN_zero (s : ℝ) (S : Config) : gridN s S 0 = S.meas (square 0 s) := by
  unfold gridN; rw [intPt_zero, smul_zero]

lemma intPt_sub (r q : ℤ × ℤ) : intPt (r - q) = intPt r - intPt q := by
  ext i; fin_cases i <;> simp [intPt]

/-- The sum of the weights. -/
noncomputable def gPsi (s : ℝ) : ℝ≥0∞ := ∑' r, psi s r

lemma gPsi_ne_top {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : gPsi s ≠ ⊤ :=
  (summable_dec_grid hs hs1).tsum_ofReal_ne_top

lemma gPsi_ne_zero (s : ℝ) : gPsi s ≠ 0 := by
  intro h
  have h1 := ENNReal.tsum_eq_zero.mp h 0
  unfold psi at h1
  rw [ENNReal.ofReal_eq_zero] at h1
  exact absurd (dec_pos (s • intPt 0)) (not_lt.mpr h1)

lemma gPsi_toReal_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (gPsi s).toReal ≤ (s ^ 4)⁻¹ * ∑' r : ℤ × ℤ, dec (intPt r) := by
  unfold gPsi psi
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    tsum_congr fun r : ℤ × ℤ => ENNReal.toReal_ofReal (dec_pos (s • intPt r)).le, ← tsum_mul_left]
  exact (summable_dec_grid hs hs1).tsum_le_tsum (fun r => dec_smul_le hs hs1 (intPt r))
    (summable_dec_int.mul_left _)

lemma mem_square_norm {z x : Plane} {s : ℝ} (hx : x ∈ square z s) : ‖x - z‖ ≤ 2 * s :=
  mem_closedBall_iff_norm.mp (square_subset_ball z s hx)

/-- The attraction of the points near the origin. -/
lemma nbr_le_grid {s : ℝ} (hs : 0 < s) (hs1 : 2 * s ≤ 1) (ξ : Config) {x : Plane} (hx : ‖x‖ ≤ 1) :
    nbr ξ x ≤ 1296 * ∑' r, psi s r * gridN s ξ r := by
  unfold nbr
  refine (lintegral_le_grid ξ.meas hs (c := fun r => 1296 * psi s r) fun r y hy => ?_).trans
    (le_of_eq ?_)
  · unfold psi
    rw [show (1296 : ℝ≥0∞) = ENNReal.ofReal 1296 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : dec (x - y) ≤ 9 * dec y := by
      rw [← dec_neg y]
      exact dec_near (by rwa [sub_neg_eq_add, sub_add_cancel])
    have h2 : dec y ≤ 9 * dec (s • intPt r) := dec_near ((mem_square_norm hy).trans hs1)
    have h3 := dc3_le_dec (x - y)
    linarith
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun r => mul_assoc _ _ _

/-- `∑ ψ_r n_r²`. -/
noncomputable def gPhi (s : ℝ) (ξ : Config) : ℝ≥0∞ := ∑' r, psi s r * gridN s ξ r ^ 2

lemma measurable_gPhi (s : ℝ) : Measurable (gPhi s) :=
  Measurable.tsum fun r => ((measurable_gridN s r).pow_const 2).const_mul _

lemma mul_grid_le (s : ℝ) (ξ : Config) (n : ℝ≥0∞) :
    2 * (n * ∑' r, psi s r * gridN s ξ r) ≤ gPsi s * n ^ 2 + gPhi s ξ := by
  unfold gPsi gPhi
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  calc 2 * (n * (psi s r * gridN s ξ r)) = psi s r * (2 * (n * gridN s ξ r)) := by ring
    _ ≤ psi s r * (n ^ 2 + gridN s ξ r ^ 2) := mul_le_mul_right (ennreal_two_mul_le _ _) _
    _ = _ := by ring

/-! ### The repulsion in a small square -/

/-- A lower bound for the potential in a square of side `s`. -/
noncomputable def vs (s : ℝ) : ℝ := (2 ^ 13 * s ^ 12)⁻¹

lemma vs_le_V {s r : ℝ} (hs1 : 4 * s ≤ 1) (hr : 0 < r) (hrs : r ≤ 2 * s) : vs s ≤ V r := by
  have hs : 0 < s := by linarith
  have h1 : r ^ 6 ≤ (2 * s) ^ 6 := pow_le_pow_left₀ hr.le hrs 6
  have h2 : (2 * s) ^ 6 ≤ 1 / 64 := by
    calc (2 * s) ^ 6 ≤ (1 / 2) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
      _ = _ := by norm_num
  have h3 : ((2 * s) ^ 6)⁻¹ ≤ (r ^ 6)⁻¹ := inv_anti₀ (by positivity) h1
  have h4 : 64 ≤ ((2 * s) ^ 6)⁻¹ := by
    rw [show (64 : ℝ) = (1 / 64)⁻¹ by norm_num]; exact inv_anti₀ (by positivity) h2
  have e : V r = (r ^ 6)⁻¹ ^ 2 - 2 * (r ^ 6)⁻¹ := by
    unfold V; rw [show r ^ 12 = (r ^ 6) ^ 2 by ring, ← inv_pow]
  have e2 : vs s = ((2 * s) ^ 6)⁻¹ ^ 2 / 2 := by
    unfold vs; rw [← inv_pow]; field_simp
  rw [e, e2]
  have h5 := pow_le_pow_left₀ (by positivity) h3 2
  nlinarith

lemma dist_square_le {z x y : Plane} {s : ℝ} (hx : x ∈ square z s) (hy : y ∈ square z s) :
    ‖x - y‖ ≤ 2 * s := by
  refine norm_le_of_coord fun i => ?_
  have e : (x - y) i = x i - y i := rfl
  rw [e, abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

lemma energy_ge_small {s : ℝ} (hs1 : 4 * s ≤ 1) {n : ℕ} {x : Fin n → Plane}
    (hxi : Function.Injective x) (hx : ∀ i, x i ∈ square 0 s) :
    vs s * ((n : ℝ) ^ 2 - n) / 2 ≤ energy x := by
  have h1 := sum_offdiag_eq_two_energy x
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else vs s) ≤
      ∑ i, ∑ j, if i = j then (0 : ℝ) else V (dist (x i) (x j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      refine vs_le_V hs1 (dist_pos.mpr (hxi.ne h)) ?_
      rw [dist_eq_norm]; exact dist_square_le (hx i) (hx j)
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else vs s) =
      vs s * ((n : ℝ) ^ 2 - n) := by
    have : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else vs s) = n * vs s - vs s := by
      intro i
      have e : ∀ j : Fin n, (if i = j then (0 : ℝ) else vs s) = vs s - if i = j then vs s else 0 := by
        intro j; split_ifs <;> ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- When the square contains many points, compared to its neighbours, the weight is at most `1`. -/
lemma gWeight_le_one {s : ℝ} (hs : 0 < s) (hs1 : 4 * s ≤ 1) (hβ : 0 < β)
    (hv : 4 * (1944 * (gPsi s).toReal + |μ|) ≤ vs s) {ξ : Config} {n : ℕ} {x : Fin n → Plane}
    (hxi : Function.Injective x) (hx : ∀ i, x i ∈ square 0 s) (hn : 2 ≤ n)
    (hb : gPhi s ξ ≤ 2 * gPsi s * (n : ℝ≥0∞) ^ 2) : gWeight β μ ξ x ≤ 1 := by
  have hΨ := gPsi_ne_top hs (by linarith)
  have h1 : ∑ i, nbr ξ (x i) ≤ 1944 * (gPsi s * (n : ℝ≥0∞) ^ 2) := by
    calc ∑ i, nbr ξ (x i) ≤ ∑ _i : Fin n, 1296 * ∑' r, psi s r * gridN s ξ r := by
          refine Finset.sum_le_sum fun i _ => nbr_le_grid hs (by linarith) ξ ?_
          have := mem_square_norm (hx i)
          rw [sub_zero] at this
          linarith
      _ = 648 * (2 * ((n : ℝ≥0∞) * ∑' r, psi s r * gridN s ξ r)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 648 * (gPsi s * (n : ℝ≥0∞) ^ 2 + 2 * gPsi s * (n : ℝ≥0∞) ^ 2) :=
          mul_le_mul_right ((mul_grid_le s ξ n).trans (add_le_add_right hb _)) _
      _ = _ := by ring
  have ht : 1944 * (gPsi s * (n : ℝ≥0∞) ^ 2) ≠ ⊤ := by finiteness
  have h2 := outer_ge (ne_top_of_le_ne_top ht h1)
  have h3 := ENNReal.toReal_mono ht h1
  have h4 : (1944 * (gPsi s * (n : ℝ≥0∞) ^ 2)).toReal = 1944 * ((gPsi s).toReal * (n : ℝ) ^ 2) := by
    simp
  rw [h4] at h3
  have h5 := energy_ge_small hs1 hxi hx
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h6 : μ * n ≤ |μ| * (n : ℝ) ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self μ) (Nat.cast_nonneg (α := ℝ) n)
    have h8 := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith) (abs_nonneg μ)
    linarith
  have h7 : 4 * (1944 * (gPsi s).toReal + |μ|) * ((n : ℝ) ^ 2 / 4) ≤
      vs s * ((n : ℝ) ^ 2 / 4) := mul_le_mul_of_nonneg_right hv (by positivity)
  have h8 : 0 ≤ vs s := by unfold vs; positivity
  have h9 : vs s * ((n : ℝ) ^ 2 / 4) ≤ vs s * ((n : ℝ) ^ 2 - n) / 2 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) ^ 2 - n) / 2 by nlinarith) h8
    linarith
  unfold gWeight
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
  have h10 : 0 ≤ energy x + outer x ξ - μ * n := by linarith
  nlinarith

/-! ### The partition function -/

lemma partG_ge (β μ : ℝ) (Λ : Set Plane) (ξ : Config) :
    ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) ≤ partG β μ Λ ξ := by
  unfold partG poissonInt
  refine le_mul_of_one_le_right zero_le ?_
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  have e : ∀ x : Fin 0 → Plane, gWeight β μ ξ x = 1 := by
    intro x; simp [gWeight, energy, outer]
  simp only [e]
  rw [setLIntegral_one, Measure.volume_pi_eq_dirac]
  simp

lemma partG_ne_zero (β μ : ℝ) (Λ : Set Plane) (ξ : Config) : partG β μ Λ ξ ≠ 0 := by
  refine ne_of_gt (lt_of_lt_of_le ?_ (partG_ge β μ Λ ξ))
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- Integration over the added points. -/
lemma Config.setLIntegral_add (S : Config) {Λ : Set Plane} (hΛ : MeasurableSet Λ) {n : ℕ}
    {x : Fin n → Plane} (hxi : Function.Injective x) (hx : ∀ i, x i ∈ Λ) (f : Plane → ℝ≥0∞) :
    ∫⁻ y in Λ, f y ∂((S.out Λ).add x).meas = ∑ i, f (x i) := by
  rw [← Config.meas_inn _ hΛ]
  exact Config.lintegral_of_range hxi (Config.inn_add hx) f

lemma Config.meas_add (S : Config) {Λ : Set Plane} (hΛ : MeasurableSet Λ) {n : ℕ}
    {x : Fin n → Plane} (hxi : Function.Injective x) (hx : ∀ i, x i ∈ Λ) :
    ((S.out Λ).add x).meas Λ = n := by
  have h := S.setLIntegral_add hΛ hxi hx fun _ => 1
  rw [setLIntegral_one] at h
  rw [h]; simp

lemma ae_injective (n : ℕ) : ∀ᵐ x : Fin n → Plane, Function.Injective x := volume_not_injective n

/-! ### The second moment -/

/-- The bound for the exceptional event. -/
noncomputable def K1 : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (4 ^ n / n.factorial)

lemma K1_ne_top : K1 ≠ ⊤ := (Real.summable_pow_div_factorial 4).tsum_ofReal_ne_top

/-- The contribution of the exceptional event. -/
noncomputable def badF (s : ℝ) (S : Config) : ℝ≥0∞ :=
  open Classical in
  if gPhi s (S.out (square 0 s)) ≤ 2 * gPsi s * S.meas (square 0 s) ^ 2 ∧ 2 ≤ S.meas (square 0 s) then
    S.meas (square 0 s) ^ 2 else 0

lemma measurable_badF (s : ℝ) : Measurable (badF s) := by
  have h1 : Measurable fun S : Config => S.meas (square 0 s) :=
    Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))
  have h2 : Measurable fun S : Config => gPhi s (S.out (square 0 s)) :=
    (measurable_gPhi s).comp (Config.measurable_out (measurableSet_square _ _))
  unfold badF
  exact Measurable.ite ((measurableSet_le h2 ((h1.pow_const 2).const_mul _)).inter
    (measurableSet_le measurable_const h1)) (h1.pow_const 2) measurable_const

lemma lintegral_badF_le (hP : IsGibbs β μ P) {s : ℝ} (hs : 0 < s) (hs1 : 4 * s ≤ 1) (hβ : 0 < β)
    (hv : 4 * (1944 * (gPsi s).toReal + |μ|) ≤ vs s) : ∫⁻ S, badF s S ∂P ≤ K1 := by
  haveI := hP.prob
  have hΛ := measurableSet_square 0 s
  rw [hP.dlr 0 s hs _ (measurable_badF s)]
  have key : ∀ S : Config, (partG β μ (square 0 s) (S.out (square 0 s)))⁻¹ *
      poissonInt (square 0 s) (fun _ x => gWeight β μ (S.out (square 0 s)) x *
        badF s ((S.out (square 0 s)).add x)) ≤ K1 := by
    intro S
    set ξ := S.out (square 0 s) with hξ
    set E := ENNReal.ofReal (Real.exp (-(volume (square 0 s)).toReal)) with hE
    have h1 : poissonInt (square 0 s) (fun _ x => gWeight β μ ξ x * badF s (ξ.add x)) ≤
        E * K1 := by
      refine (poissonInt_mono_ae hΛ (g := fun n _ => (n : ℝ≥0∞) ^ 2) fun n => ?_).trans ?_
      · filter_upwards [ae_injective n] with x hxi hx
        have e1 : (ξ.add x).out (square 0 s) = ξ := Config.out_add hx
        have e2 : (ξ.add x).meas (square 0 s) = n := S.meas_add hΛ hxi hx
        unfold badF
        rw [e1, e2]
        split_ifs with h
        · have hn : 2 ≤ n := by exact_mod_cast h.2
          calc _ ≤ 1 * (n : ℝ≥0∞) ^ 2 :=
                mul_le_mul_left (gWeight_le_one hs hs1 hβ hv hxi hx hn h.1) _
            _ = _ := one_mul _
        · rw [mul_zero]; exact zero_le
      · unfold poissonInt K1
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
        rw [setLIntegral_const, volume_pi_pi]
        have h2 : ∏ _i : Fin n, volume (square 0 s) ≤ 1 := by
          refine Finset.prod_le_one' fun i _ => ?_
          rw [volume_square 0 hs.le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hs.le (by linarith))
        have h3 : (n : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (4 ^ n) := by
          have : n ^ 2 ≤ 4 ^ n := by
            calc n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
              _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [ENNReal.ofReal_pow (by norm_num)]
          have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by simp
          rw [h4]; exact_mod_cast this
        calc (n.factorial : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) ^ 2 * ∏ _i : Fin n, volume (square 0 s))
            ≤ (n.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (4 ^ n) * 1) := by gcongr
          _ = _ := by
              rw [mul_one, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
                ENNReal.div_eq_inv_mul]
    calc _ ≤ E⁻¹ * (E * K1) := by
          refine mul_le_mul' (ENNReal.inv_le_inv.mpr (partG_ge β μ _ ξ)) h1
      _ = K1 := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top, one_mul]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

lemma lintegral_shift (hP : Stationary P) {F : Config → ℝ≥0∞} (hF : Measurable F) (z : Plane) :
    ∫⁻ S, F (S.shift z) ∂P = ∫⁻ S, F S ∂P := by
  conv_rhs => rw [← hP.shift z]
  rw [lintegral_map hF (Config.measurable_shift' z)]

lemma gridN_shift (s : ℝ) (S : Config) (r : ℤ × ℤ) :
    (S.shift (-(s • intPt r))).meas (square 0 s) = gridN s S r := by
  unfold gridN
  rw [S.meas_shift_set (measurableSet_square 0 s)]
  congr 1; ext x
  refine forall_congr' fun i => ?_
  have e : (x + -(s • intPt r)) i = x i - (s • intPt r) i := by simp [sub_eq_add_neg]
  have e0 : (0 : Plane) i = 0 := rfl
  rw [e, e0]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

open Classical in
/-- The truncated second moment. -/
noncomputable def secT (k : ℕ) (s : ℝ) (S : Config) : ℝ≥0∞ :=
  if tmean S ≤ k then S.meas (square 0 s) ^ 2 else 0

lemma measurable_secT (k : ℕ) (s : ℝ) : Measurable (secT k s) := by
  have h1 : Measurable fun S : Config => S.meas (square 0 s) :=
    Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))
  exact Measurable.ite (measurableSet_le measurable_tmean measurable_const) (h1.pow_const 2)
    measurable_const

lemma lintegral_secT_ne_top (hP : Stationary P) {s : ℝ} (hs1 : 4 * s ≤ 1) (k : ℕ) :
    ∫⁻ S, secT k s S ∂P ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (pair_finite hP k) (lintegral_mono fun S => ?_)
  unfold secT
  by_cases h : tmean S ≤ k
  · simp only [if_pos h]
    calc S.meas (square 0 s) ^ 2 = ∫⁻ _ in square 0 s, S.meas (square 0 s) ∂S.meas := by
          rw [setLIntegral_const, pow_two]
      _ ≤ ∫⁻ x in square 0 s, Dg S x ∂S.meas := by
          refine setLIntegral_mono' (measurableSet_square 0 s) fun x hx => measure_mono fun y hy => ?_
          rw [mem_closedBall_iff_norm]
          have := dist_square_le hy hx
          linarith
      _ ≤ _ := by
          refine lintegral_mono_set fun x hx i => ⟨(hx i).1, (hx i).2.trans_le ?_⟩
          linarith
  · rw [if_neg h]; exact zero_le

/-- The uniform bound for the truncated second moment. -/
lemma lintegral_secT_le (hG : IsGibbs β μ P) (hP : Stationary P) {s : ℝ} (hs : 0 < s)
    (hs1 : 4 * s ≤ 1) (hβ : 0 < β) (hv : 4 * (1944 * (gPsi s).toReal + |μ|) ≤ vs s) (k : ℕ) :
    ∫⁻ S, secT k s S ∂P ≤ 2 * (4 + K1) := by
  classical
  haveI := hP.prob
  have hΨ := gPsi_ne_top hs (by linarith : s ≤ 1)
  have hΨ0 := gPsi_ne_zero s
  have h2Ψ0 : 2 * gPsi s ≠ 0 := mul_ne_zero two_ne_zero hΨ0
  have h2Ψ : 2 * gPsi s ≠ ⊤ := by finiteness
  set m := ∫⁻ S, secT k s S ∂P with hm
  have hmt : m ≠ ⊤ := lintegral_secT_ne_top hP hs1 k
  -- the pointwise inequality
  have hpt : ∀ S : Config, secT k s S ≤
      (4 + (2 * gPsi s)⁻¹ * ∑' r, psi s r * secT k s (S.shift (-(s • intPt r)))) + badF s S := by
    intro S
    by_cases h : tmean S ≤ k
    · have e : ∀ r, secT k s (S.shift (-(s • intPt r))) = gridN s S r ^ 2 := by
        intro r; unfold secT
        rw [tmean_shift, if_pos h, gridN_shift]
      simp only [e]
      unfold secT badF
      rw [if_pos h]
      set N := S.meas (square 0 s) with hN
      by_cases h2 : 2 ≤ N
      · by_cases h3 : gPhi s (S.out (square 0 s)) ≤ 2 * gPsi s * N ^ 2
        · rw [if_pos ⟨h3, h2⟩]; exact le_add_self
        · have h4 : 2 * gPsi s * N ^ 2 ≤ ∑' r, psi s r * gridN s S r ^ 2 := by
            refine (not_le.mp h3).le.trans (ENNReal.tsum_le_tsum fun r => ?_)
            gcongr
            exact gridN_out_le s S (measurableSet_square 0 s) r
          refine le_trans ?_ (le_add_right le_add_self)
          calc N ^ 2 = (2 * gPsi s)⁻¹ * (2 * gPsi s * N ^ 2) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel h2Ψ0 h2Ψ, one_mul]
            _ ≤ _ := mul_le_mul_right h4 _
      · refine le_trans ?_ (le_add_right (le_add_right le_rfl))
        calc N ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ zero_le (not_le.mp h2).le 2
          _ = 4 := by norm_num
    · unfold secT; rw [if_neg h]; exact zero_le
  have hms : ∀ r, Measurable fun S : Config => psi s r * secT k s (S.shift (-(s • intPt r))) :=
    fun r => ((measurable_secT k s).comp (Config.measurable_shift' _)).const_mul _
  have hsum : ∫⁻ S, ∑' r, psi s r * secT k s (S.shift (-(s • intPt r))) ∂P = gPsi s * m := by
    rw [lintegral_tsum fun r => (hms r).aemeasurable]
    unfold gPsi
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun r => ?_
    have hmr : Measurable fun S : Config => secT k s (S.shift (-(s • intPt r))) :=
      (measurable_secT k s).comp (Config.measurable_shift' _)
    rw [lintegral_const_mul _ hmr, lintegral_shift hP (measurable_secT k s)]
  have h1 : m ≤ (4 + K1) + m / 2 := by
    calc m ≤ ∫⁻ S, (4 + (2 * gPsi s)⁻¹ * ∑' r, psi s r * secT k s (S.shift (-(s • intPt r)))) +
          badF s S ∂P := lintegral_mono hpt
      _ = (4 + (2 * gPsi s)⁻¹ * (gPsi s * m)) + ∫⁻ S, badF s S ∂P := by
          rw [lintegral_add_right _ (measurable_badF s), lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (Measurable.tsum hms), hsum]
      _ ≤ (4 + (2 * gPsi s)⁻¹ * (gPsi s * m)) + K1 :=
          add_le_add_right (lintegral_badF_le hG hs hs1 hβ hv) _
      _ = _ := by
          have : (2 * gPsi s)⁻¹ * (gPsi s * m) = m / 2 := by
            rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
              ENNReal.div_eq_inv_mul]
            calc 2⁻¹ * (gPsi s)⁻¹ * (gPsi s * m) = 2⁻¹ * ((gPsi s)⁻¹ * gPsi s) * m := by ring
              _ = _ := by rw [ENNReal.inv_mul_cancel hΨ0 hΨ, mul_one]
          rw [this]; ring
  have h2 : m / 2 ≤ 4 + K1 := by
    have h3 : m / 2 + m / 2 ≤ (4 + K1) + m / 2 := by rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hmt two_ne_zero)).mp h3
  calc m = 2 * (m / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := mul_le_mul_right h2 _

/-- The choice of the side. -/
lemma exists_side (μ : ℝ) : ∃ s : ℝ, 0 < s ∧ 4 * s ≤ 1 ∧
    4 * (1944 * (gPsi s).toReal + |μ|) ≤ vs s := by
  set Y := ∑' r : ℤ × ℤ, dec (intPt r) with hY
  have hY0 : 0 ≤ Y := tsum_nonneg fun r => (dec_pos _).le
  set q := 4 + 2 ^ 15 * (1944 * Y + |μ|) with hq
  have hμ := abs_nonneg μ
  have hq4 : 4 ≤ q := by rw [hq]; nlinarith
  have hq0 : 0 < q := by linarith
  have hs1 : 4 * q⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hq0).mpr hq4
  have hs : 0 < q⁻¹ := inv_pos.mpr hq0
  refine ⟨q⁻¹, hs, hs1, ?_⟩
  have h1 := gPsi_toReal_le hs (by linarith : q⁻¹ ≤ 1)
  rw [← hY, inv_pow, inv_inv] at h1
  have e : vs q⁻¹ = q ^ 12 / 2 ^ 13 := by
    unfold vs; rw [inv_pow]; field_simp
  have h2 : (1 : ℝ) ≤ q ^ 4 := one_le_pow₀ (by linarith)
  have h3 : 2 ^ 15 * (1944 * Y + |μ|) ≤ q ^ 8 := by
    calc 2 ^ 15 * (1944 * Y + |μ|) ≤ q := by rw [hq]; linarith
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 1944 * (gPsi q⁻¹).toReal + |μ| ≤ q ^ 4 * (1944 * Y + |μ|) := by nlinarith
  have h5 : q ^ 4 * (2 ^ 15 * (1944 * Y + |μ|)) ≤ q ^ 4 * q ^ 8 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [e, le_div_iff₀ (by positivity)]
  have e2 : q ^ 12 = q ^ 4 * q ^ 8 := by ring
  rw [e2]
  nlinarith

/-- The number of points in a small square has a finite second moment. -/
theorem second_moment (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 0 < β) :
    ∃ s : ℝ, 0 < s ∧ 4 * s ≤ 1 ∧ ∫⁻ S, S.meas (square 0 s) ^ 2 ∂P ≠ ⊤ := by
  classical
  obtain ⟨s, hs, hs1, hv⟩ := exists_side μ
  refine ⟨s, hs, hs1, ?_⟩
  have h1 : ∀ᵐ S ∂P, S.meas (square 0 s) ^ 2 = ⨆ k, secT k s S := by
    filter_upwards [hG.tempered] with S hS
    have ht := tmean_lt_top hS
    refine le_antisymm ?_ (iSup_le fun k => ?_)
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt ht.ne
      refine le_trans (le_of_eq ?_) (le_iSup _ k)
      unfold secT; rw [if_pos hk.le]
    · unfold secT; split_ifs
      · exact le_rfl
      · exact zero_le
  have hmono : ∀ S, Monotone fun k => secT k s S := by
    intro S k k' h
    simp only [secT]
    by_cases h1 : tmean S ≤ k
    · rw [if_pos h1, if_pos (h1.trans (Nat.cast_le.mpr h))]
    · rw [if_neg h1]; exact zero_le
  rw [lintegral_congr_ae h1, lintegral_iSup (fun k => measurable_secT k s) fun k k' h S => hmono S h]
  refine ne_top_of_le_ne_top (b := 2 * (4 + K1)) ?_
    (iSup_le fun k => lintegral_secT_le hG hP hs hs1 hβ hv k)
  have := K1_ne_top
  finiteness

/-! ### Consequences -/

lemma lintegral_gridN_sq (hP : Stationary P) (s : ℝ) (r : ℤ × ℤ) :
    ∫⁻ S, gridN s S r ^ 2 ∂P = ∫⁻ S, S.meas (square 0 s) ^ 2 ∂P := by
  have h0 : Measurable fun S : Config => S.meas (square 0 s) :=
    Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_square _ _))
  have h1 : Measurable fun S : Config => S.meas (square 0 s) ^ 2 := h0.pow_const 2
  rw [← lintegral_shift hP h1 (-(s • intPt r))]
  simp only [gridN_shift]

lemma unit_square_cover {s : ℝ} (hs : 0 < s) :
    square 0 1 ⊆ ⋃ r : (Finset.Icc (0 : ℤ) ⌊1 / s⌋ ×ˢ Finset.Icc (0 : ℤ) ⌊1 / s⌋ : Finset (ℤ × ℤ)),
      square (s • intPt r.1) s := by
  intro x hx
  refine mem_iUnion.mpr ⟨⟨_, ?_⟩, mem_grid hs x⟩
  have key : ∀ i : Fin 2, 0 ≤ ⌊x i / s⌋ ∧ ⌊x i / s⌋ ≤ ⌊1 / s⌋ := by
    intro i
    have h1 : 0 ≤ x i := (hx i).1
    have h2 : x i ≤ 1 := by have := (hx i).2; have e : (0 : Plane) i = 0 := rfl; rw [e] at this; linarith
    exact ⟨Int.floor_nonneg.mpr (by positivity), Int.floor_mono (by gcongr)⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨key 0, key 1⟩

theorem density_ne_top (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 0 < β) :
    density P ≠ ⊤ := by
  haveI := hP.prob
  obtain ⟨s, hs, hs1, hM⟩ := second_moment hG hP hβ
  set M := ∫⁻ S, S.meas (square 0 s) ^ 2 ∂P with hMd
  set I := (Finset.Icc (0 : ℤ) ⌊1 / s⌋ ×ˢ Finset.Icc (0 : ℤ) ⌊1 / s⌋ : Finset (ℤ × ℤ)) with hI
  refine ne_top_of_le_ne_top (b := ∑ _r : I, (1 + M)) (ENNReal.sum_ne_top.mpr fun _ _ => by
    finiteness) ?_
  calc density P ≤ ∫⁻ S, ∑ r : I, (1 + gridN s S r.1 ^ 2) ∂P := by
        refine lintegral_mono fun S => ?_
        refine (measure_mono (unit_square_cover hs)).trans ((measure_iUnion_le _).trans ?_)
        rw [tsum_fintype]
        refine Finset.sum_le_sum fun r _ => ?_
        have := ennreal_mul_le 1 (gridN s S r.1)
        rwa [one_mul, one_pow] at this
    _ = ∑ r : I, ∫⁻ S, (1 + gridN s S r.1 ^ 2) ∂P :=
        lintegral_finset_sum _ fun r _ => measurable_const.add ((measurable_gridN s r.1).pow_const 2)
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [lintegral_add_left measurable_const, lintegral_gridN_sq hP, lintegral_const, measure_univ,
          mul_one]

/-- `∑_{y ∈ S} (1 + |x - y|²)⁻²`. -/
noncomputable def decS (S : Config) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (dec (x - y)) ∂S.meas

lemma measurable_decS : Measurable (Function.uncurry decS) := by
  refine Config.measurable_lintegral (α := Config × Plane) (c := Prod.fst)
    (f := fun p y => ENNReal.ofReal (dec (p.2 - y))) measurable_fst ?_
  exact (measurable_dec.comp ((measurable_snd.comp measurable_fst).sub
    measurable_snd)).ennreal_ofReal

lemma decS_shift (S : Config) (z x : Plane) : decS (S.shift z) (x + z) = decS S x := by
  unfold decS
  rw [S.meas_shift]
  refine lintegral_congr fun y => ?_
  rw [add_sub_add_right_eq_sub]

theorem pairs_ne_top (hG : IsGibbs β μ P) (hP : Stationary P) (hβ : 0 < β) :
    ∫⁻ S, ∫⁻ x in square 0 1, decS S x ∂S.meas ∂P ≠ ⊤ := by
  haveI := hP.prob
  obtain ⟨s, hs, hs1, hM⟩ := second_moment hG hP hβ
  set M := ∫⁻ S, S.meas (square 0 s) ^ 2 ∂P with hMd
  set I := (Finset.Icc (0 : ℤ) ⌊1 / s⌋ ×ˢ Finset.Icc (0 : ℤ) ⌊1 / s⌋ : Finset (ℤ × ℤ)) with hI
  have hΨ := gPsi_ne_top hs (by linarith : s ≤ 1)
  have hcell : ∀ (S : Config) (i : ℤ × ℤ), ∫⁻ x in square (s • intPt i) s, decS S x ∂S.meas ≤
      ∑' r, 9 * psi s (i - r) * (gridN s S i ^ 2 + gridN s S r ^ 2) := by
    intro S i
    have h1 : ∀ x ∈ square (s • intPt i) s, decS S x ≤ ∑' r, 9 * psi s (i - r) * gridN s S r := by
      intro x hx
      refine lintegral_le_grid S.meas hs fun r y hy => ?_
      unfold psi
      rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (dec_near ?_)
      have e : x - y - s • intPt (i - r) = (x - s • intPt i) - (y - s • intPt r) := by
        rw [intPt_sub, smul_sub]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith [mem_square_norm hx, mem_square_norm hy]
    refine (setLIntegral_mono measurable_const h1).trans ?_
    rw [setLIntegral_const, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [mul_comm]; exact ennreal_mul_le _ _
  have hE : ∀ i, ∫⁻ S, ∑' r, 9 * psi s (i - r) * (gridN s S i ^ 2 + gridN s S r ^ 2) ∂P =
      9 * gPsi s * (M + M) := by
    intro i
    have hm : ∀ r, Measurable fun S : Config => gridN s S i ^ 2 + gridN s S r ^ 2 := fun r =>
      ((measurable_gridN s i).pow_const 2).add ((measurable_gridN s r).pow_const 2)
    rw [lintegral_tsum fun r => ((hm r).const_mul _).aemeasurable]
    have h1 : ∀ r, ∫⁻ S, 9 * psi s (i - r) * (gridN s S i ^ 2 + gridN s S r ^ 2) ∂P =
        9 * psi s (i - r) * (M + M) := fun r => by
      rw [lintegral_const_mul _ (hm r), lintegral_add_left ((measurable_gridN s i).pow_const 2),
        lintegral_gridN_sq hP, lintegral_gridN_sq hP]
    simp only [h1]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    congr 2
    exact (Equiv.subLeft i).tsum_eq (psi s)
  refine ne_top_of_le_ne_top (b := ∑ _i : I, 9 * gPsi s * (M + M))
    (ENNReal.sum_ne_top.mpr fun _ _ => by finiteness) ?_
  calc _ ≤ ∫⁻ S, ∑ i : I, ∑' r, 9 * psi s (i.1 - r) * (gridN s S i.1 ^ 2 + gridN s S r ^ 2) ∂P := by
        refine lintegral_mono fun S => ?_
        refine (lintegral_mono_set (unit_square_cover hs)).trans ((lintegral_iUnion_le _ _).trans ?_)
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun i _ => hcell S i.1
    _ = ∑ i : I, ∫⁻ S, ∑' r, 9 * psi s (i.1 - r) * (gridN s S i.1 ^ 2 + gridN s S r ^ 2) ∂P := by
        refine lintegral_finset_sum _ fun i _ => Measurable.tsum fun r => ?_
        exact (((measurable_gridN s i.1).pow_const 2).add
          ((measurable_gridN s r).pow_const 2)).const_mul _
    _ = _ := Finset.sum_congr rfl fun i _ => hE i.1

end LJ.Local
