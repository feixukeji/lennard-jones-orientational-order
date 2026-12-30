import LJLocal.GibbsSecond
import LJLocal.GenSpacing
import LJExp.Defs
import LJExp.Super

/-!
# The field of the exterior

Weights `K_r = (1 + |r|)^{-n}` on the grid of unit squares, weighted counts `T_i = ∑_j K_{i-j} n_j`,
and the comparison of the interaction of a point with a configuration with these sums
(Section 11.5, *Local counts*).

The paper bounds `sup_j n_j (1 + |i - j|)^{-d}`.  Here the sums `T_i` are used instead.  They satisfy
`∑_j K_{i-j} T_j ≤ C T_i`, because `K * K ≤ C K`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n : ℝ}

/-! ### Weights -/

/-- `(1 + |v|)^{-n}`. -/
noncomputable def kd (n : ℝ) (v : Plane) : ℝ := (1 + ‖v‖) ^ (-n)

lemma kd_pos (n : ℝ) (v : Plane) : 0 < kd n v := Real.rpow_pos_of_pos (by positivity) _

lemma kd_neg (n : ℝ) (v : Plane) : kd n (-v) = kd n v := by unfold kd; rw [norm_neg]

lemma kd_sub_comm (n : ℝ) (u v : Plane) : kd n (u - v) = kd n (v - u) := by
  unfold kd; rw [norm_sub_rev]

lemma kd_zero (n : ℝ) : kd n 0 = 1 := by simp [kd]

lemma kd_le_one (hn : 0 ≤ n) (v : Plane) : kd n v ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v]) (by linarith)

lemma continuous_kd (n : ℝ) : Continuous (kd n) := by
  unfold kd
  exact (continuous_const.add continuous_norm).rpow_const fun v =>
    Or.inl (by have := norm_nonneg v; linarith : (0 : ℝ) < 1 + ‖v‖).ne'

lemma measurable_kd (n : ℝ) : Measurable (kd n) := (continuous_kd n).measurable

lemma kd_le_of (hn : 0 ≤ n) {c : ℝ} (hc : 0 < c) {u v : Plane} (h : 1 + ‖v‖ ≤ c * (1 + ‖u‖)) :
    kd n u ≤ c ^ n * kd n v := by
  unfold kd
  have h1 : (c * (1 + ‖u‖)) ^ (-n) ≤ (1 + ‖v‖) ^ (-n) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
  rw [Real.mul_rpow hc.le (by positivity), Real.rpow_neg hc.le] at h1
  have h2 : 0 < c ^ n := by positivity
  calc (1 + ‖u‖) ^ (-n) = c ^ n * ((c ^ n)⁻¹ * (1 + ‖u‖) ^ (-n)) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2.le

lemma intPt_sub (r s : ℤ × ℤ) : intPt (r - s) = intPt r - intPt s := by
  ext i; fin_cases i <;> simp [intPt]

lemma summable_int {b : ℝ} (hb : 1 < b) : Summable fun k : ℤ => (1 + |(k : ℝ)|) ^ (-b) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((Real.summable_abs_int_rpow hb).add
      (summable_of_finite_support (f := fun k : ℤ => if k = 0 then (1 : ℝ) else 0)
        ((Set.finite_singleton 0).subset fun k hk => by
          by_contra hne; exact hk (if_neg hne))))
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, if_true]
    have : (0 : ℝ) ≤ (0 : ℝ) ^ (-b) := Real.rpow_nonneg le_rfl _
    linarith
  · rw [if_neg hk, add_zero]
    have : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    exact Real.rpow_le_rpow_of_nonpos this (by linarith) (by linarith)

lemma summable_kd (hn : 2 < n) : Summable fun r : ℤ × ℤ => kd n (intPt r) := by
  have h := summable_int (b := n / 2) (by linarith)
  refine Summable.of_nonneg_of_le (fun r => (kd_pos n _).le) (fun r => ?_)
    (h.mul_of_nonneg h (fun _ => by positivity) (fun _ => by positivity))
  have h0 : |(r.1 : ℝ)| ≤ ‖intPt r‖ := by simpa [intPt] using abs_coord_le (intPt r) 0
  have h1 : |(r.2 : ℝ)| ≤ ‖intPt r‖ := by simpa [intPt] using abs_coord_le (intPt r) 1
  have e : kd n (intPt r) = ((1 + ‖intPt r‖) * (1 + ‖intPt r‖)) ^ (-(n / 2)) := by
    unfold kd
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; ring
  rw [e, ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- The weight `K_r`. -/
noncomputable def kw (n : ℝ) (r : ℤ × ℤ) : ℝ≥0∞ := ENNReal.ofReal (kd n (intPt r))

lemma kw_comm (n : ℝ) (r s : ℤ × ℤ) : kw n (r - s) = kw n (s - r) := by
  unfold kw; rw [intPt_sub, intPt_sub, kd_sub_comm]

lemma kw_zero (n : ℝ) : kw n 0 = 1 := by
  have : intPt (0 : ℤ × ℤ) = 0 := by ext i; fin_cases i <;> simp [intPt]
  rw [kw, this, kd_zero, ENNReal.ofReal_one]

lemma kw_ne_top (n : ℝ) (r : ℤ × ℤ) : kw n r ≠ ⊤ := ENNReal.ofReal_ne_top

/-- `∑_r K_r`. -/
noncomputable def kap (n : ℝ) : ℝ≥0∞ := ∑' r, kw n r

lemma kap_ne_top (hn : 2 < n) : kap n ≠ ⊤ := (summable_kd hn).tsum_ofReal_ne_top

lemma one_le_kap (n : ℝ) : 1 ≤ kap n := kw_zero n ▸ ENNReal.le_tsum 0

lemma tsum_kw (n : ℝ) (i : ℤ × ℤ) : ∑' j, kw n (i - j) = kap n :=
  (Equiv.subLeft i).tsum_eq (kw n)

/-- `K * K ≤ C K`. -/
lemma kw_conv (hn : 0 ≤ n) (i j : ℤ × ℤ) :
    ∑' k, kw n (i - k) * kw n (k - j) ≤ ENNReal.ofReal (2 ^ n) * (2 * kap n) * kw n (i - j) := by
  have key : ∀ k, kw n (i - k) * kw n (k - j) ≤
      ENNReal.ofReal (2 ^ n) * kw n (i - j) * (kw n (i - k) + kw n (k - j)) := by
    intro k
    have hhalf : ∀ u : Plane, 1 + ‖intPt (i - j)‖ ≤ 2 * (1 + ‖u‖) →
        ENNReal.ofReal (kd n u) ≤ ENNReal.ofReal (2 ^ n) * kw n (i - j) := by
      intro u hu
      rw [kw, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (kd_le_of hn two_pos hu)
    have htri : ‖intPt (i - j)‖ ≤ ‖intPt (i - k)‖ + ‖intPt (k - j)‖ := by
      have : intPt (i - j) = intPt (i - k) + intPt (k - j) := by
        rw [intPt_sub, intPt_sub, intPt_sub]; abel
      rw [this]; exact norm_add_le _ _
    rw [mul_add]
    rcases le_total ‖intPt (k - j)‖ ‖intPt (i - k)‖ with h | h
    · refine le_trans ?_ le_add_self
      exact mul_le_mul_left (hhalf _ (by linarith)) _
    · refine le_trans ?_ le_self_add
      rw [mul_comm (kw n (i - k))]
      exact mul_le_mul_left (hhalf _ (by linarith)) _
  refine (ENNReal.tsum_le_tsum key).trans (le_of_eq ?_)
  have e : ∑' k, kw n (k - j) = kap n := (Equiv.subRight j).tsum_eq (kw n)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, tsum_kw, e]
  ring

/-! ### Weighted counts -/

/-- The unit square at `r ∈ ℤ²`. -/
def cell (r : ℤ × ℤ) : Set Plane := Local.square (intPt r) 1

lemma measurableSet_cell (r : ℤ × ℤ) : MeasurableSet (cell r) := measurableSet_square _ _

lemma one_smul_cell (r : ℤ × ℤ) : Local.square ((1 : ℝ) • intPt r) 1 = cell r := by
  rw [one_smul]; rfl

lemma iUnion_cell : ⋃ r, cell r = univ := by
  have := iUnion_grid one_pos
  simpa only [one_smul_cell] using this

lemma disjoint_cell : Pairwise (Function.onFun Disjoint cell) := by
  intro r s hrs
  refine Set.disjoint_left.mpr fun x hx hy => hrs ?_
  have key : ∀ (a b : ℤ) (u : ℝ), (a : ℝ) ≤ u → u < a + 1 → (b : ℝ) ≤ u → u < b + 1 → a = b := by
    intro a b u h1 h2 h3 h4
    have h5 : (a : ℝ) < b + 1 := by linarith
    have h6 : (b : ℝ) < a + 1 := by linarith
    have h7 : a < b + 1 := by exact_mod_cast h5
    have h8 : b < a + 1 := by exact_mod_cast h6
    omega
  have x0 := hx 0; have x1 := hx 1; have y0 := hy 0; have y1 := hy 1
  simp only [intPt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at x0 x1 y0 y1
  exact Prod.ext (key _ _ _ x0.1 x0.2 y0.1 y0.2) (key _ _ _ x1.1 x1.2 y1.1 y1.2)

/-- Number of points in the unit square at `r`. -/
noncomputable def cnt (S : Config) (r : ℤ × ℤ) : ℝ≥0∞ := S.meas (cell r)

lemma measurable_cnt (r : ℤ × ℤ) : Measurable fun S : Config => cnt S r :=
  Config.measurable_meas_set measurable_id (measurable_snd (measurableSet_cell r))

lemma cnt_ne_top (S : Config) (r : ℤ × ℤ) : cnt S r ≠ ⊤ := by
  have := (gridN_lt_top 1 S r).ne
  rwa [gridN, one_smul_cell] at this

/-- `T_i = ∑_j K_{i-j} n_j`. -/
noncomputable def Tf (n : ℝ) (S : Config) (i : ℤ × ℤ) : ℝ≥0∞ := ∑' j, kw n (i - j) * cnt S j

lemma measurable_Tf (n : ℝ) (i : ℤ × ℤ) : Measurable fun S : Config => Tf n S i :=
  Measurable.tsum fun j => (measurable_cnt j).const_mul _

lemma cnt_le_Tf (n : ℝ) (S : Config) (i : ℤ × ℤ) : cnt S i ≤ Tf n S i := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
  rw [sub_self, kw_zero, one_mul]

lemma tsum_kw_Tf (hn : 0 ≤ n) (S : Config) (i : ℤ × ℤ) :
    ∑' j, kw n (i - j) * Tf n S j ≤ ENNReal.ofReal (2 ^ n) * (2 * kap n) * Tf n S i := by
  unfold Tf
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun k => ?_
  simp only [← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (by simpa only [mul_assoc] using kw_conv hn i k) _

lemma cnt_out (S : Config) (i j : ℤ × ℤ) :
    cnt (S.out (cell i)) j = if j = i then 0 else cnt S j := by
  rw [cnt, S.meas_out (measurableSet_cell i), Measure.restrict_apply (measurableSet_cell j)]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h]
    congr 1
    exact inter_eq_left.mpr (disjoint_left.mp (disjoint_cell h))

lemma Tf_out_le (n : ℝ) (S : Config) (i j : ℤ × ℤ) : Tf n (S.out (cell i)) j ≤ Tf n S j := by
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
  rw [cnt_out]
  split_ifs
  · exact zero_le
  · exact le_rfl

/-! ### The interaction with a configuration -/

lemma norm_cell {x : Plane} {i : ℤ × ℤ} (hx : x ∈ cell i) : ‖x - intPt i‖ ≤ 2 := by
  have := square_subset_ball _ _ hx
  rw [mem_closedBall_iff_norm] at this
  linarith

/-- `∑_{y ∈ ξ} (1 + |x - y|)^{-n}`. -/
noncomputable def nb (n : ℝ) (ξ : Config) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (kd n (x - y)) ∂ξ.meas

lemma nb_le_Tf (hn : 0 ≤ n) (ξ : Config) {x : Plane} {i : ℤ × ℤ} (hx : x ∈ cell i) :
    nb n ξ x ≤ ENNReal.ofReal (5 ^ n) * Tf n ξ i := by
  have h := lintegral_le_grid ξ.meas one_pos (f := fun y => ENNReal.ofReal (kd n (x - y)))
    (c := fun r => ENNReal.ofReal (5 ^ n) * kw n (i - r)) fun r y hy => by
      rw [one_smul_cell] at hy
      rw [kw, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (kd_le_of hn (by norm_num) ?_)
      have e : intPt (i - r) = (x - y) - (x - intPt i) + (y - intPt r) := by
        rw [intPt_sub]; abel
      have h1 := norm_add_le ((x - y) - (x - intPt i)) (y - intPt r)
      have h2 := norm_sub_le (x - y) (x - intPt i)
      rw [← e] at h1
      have h3 := norm_cell hx
      have h4 := norm_cell hy
      have h5 := norm_nonneg (x - y)
      linarith
  refine h.trans (le_of_eq ?_)
  simp only [one_smul_cell, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  rfl

lemma Tf_le_nb (hn : 0 ≤ n) (ξ : Config) {x : Plane} {i : ℤ × ℤ} (hx : x ∈ cell i) :
    Tf n ξ i ≤ ENNReal.ofReal (5 ^ n) * nb n ξ x := by
  have h : ∀ r, kw n (i - r) * cnt ξ r ≤
      ∫⁻ y in cell r, ENNReal.ofReal (5 ^ n) * ENNReal.ofReal (kd n (x - y)) ∂ξ.meas := by
    intro r
    rw [cnt, ← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_cell r) fun y hy => ?_
    rw [kw, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (kd_le_of hn (by norm_num) ?_)
    have e : x - y = intPt (i - r) + (x - intPt i) - (y - intPt r) := by
      rw [intPt_sub]; abel
    have h1 := norm_sub_le (intPt (i - r) + (x - intPt i)) (y - intPt r)
    have h2 := norm_add_le (intPt (i - r)) (x - intPt i)
    rw [← e] at h1
    have h3 := norm_cell hx
    have h4 := norm_cell hy
    have h5 := norm_nonneg (intPt (i - r))
    linarith
  refine (ENNReal.tsum_le_tsum h).trans (le_of_eq ?_)
  rw [← lintegral_iUnion (fun r => measurableSet_cell r) disjoint_cell, iUnion_cell,
    Measure.restrict_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

lemma V_zero (hn : 2 < n) (hm : n < m) : Gen.V m n 0 = 0 := by
  unfold Gen.V
  rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  simp

/-- `V(r) ≥ -D (1 + r)^{-n}`, and `(1 + r)^{-n} ≤ |V(r)| ≤ D (1 + r)^{-n}` for `r ≥ 1`. -/
lemma V_bounds (hn : 2 < n) (hm : n < m) : ∃ D : ℝ, 0 < D ∧
    (∀ r : ℝ, 0 ≤ r → -(D * (1 + r) ^ (-n)) ≤ Gen.V m n r) ∧
    ∀ r : ℝ, 1 ≤ r → (1 + r) ^ (-n) ≤ |Gen.V m n r| ∧ |Gen.V m n r| ≤ D * (1 + r) ^ (-n) := by
  have hmn : 0 < m - n := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  set D : ℝ := 2 ^ n * (m / (m - n)) with hD
  have hq : 1 ≤ m / (m - n) := by rw [le_div_iff₀ hmn]; linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hfar : ∀ r : ℝ, 1 ≤ r → Gen.V m n r ≤ -(1 + r) ^ (-n) ∧
      -(D * (1 + r) ^ (-n)) ≤ Gen.V m n r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have h1 : r ^ (-m) ≤ r ^ (-n) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have h2 : (1 + r) ^ (-n) ≤ r ^ (-n) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
    have h3 : r ^ (-n) ≤ 2 ^ n * (1 + r) ^ (-n) := by
      have h4 : (2 * r) ^ (-n) ≤ (1 + r) ^ (-n) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hr0.le, Real.rpow_neg (by norm_num)] at h4
      calc r ^ (-n) = 2 ^ n * ((2 ^ n)⁻¹ * r ^ (-n)) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2n.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 h2n.le
    have h5 : 0 < r ^ (-m) := Real.rpow_pos_of_pos hr0 _
    have h6 : 0 < r ^ (-n) := Real.rpow_pos_of_pos hr0 _
    unfold Gen.V
    constructor
    · rw [div_le_iff₀ hmn]
      nlinarith
    · rw [le_div_iff₀ hmn]
      have e : -(D * (1 + r) ^ (-n)) * (m - n) = -(m * (2 ^ n * (1 + r) ^ (-n))) := by
        rw [hD]; field_simp
      rw [e]
      nlinarith
  refine ⟨D, by positivity, fun r hr => ?_, fun r hr => ?_⟩
  · rcases le_or_gt 1 r with h | h
    · exact (hfar r h).2
    · have h1 : -1 ≤ Gen.V m n r := by
        rcases hr.eq_or_lt with h0 | h0
        · rw [← h0, V_zero hn hm]; norm_num
        · exact (Gen.V_gt hn0 hm h0 h.ne).le
      have h2 : (2 : ℝ) ^ (-n) ≤ (1 + r) ^ (-n) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.rpow_neg (by norm_num)] at h2
      have h3 : 1 ≤ 2 ^ n * (1 + r) ^ (-n) := by
        calc (1 : ℝ) = 2 ^ n * (2 ^ n)⁻¹ := (mul_inv_cancel₀ h2n.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 h2n.le
      have h4 : 2 ^ n * (1 + r) ^ (-n) ≤ D * (1 + r) ^ (-n) := by
        have h5 : 0 < (1 + r) ^ (-n) := Real.rpow_pos_of_pos (by linarith) _
        refine mul_le_mul_of_nonneg_right ?_ h5.le
        rw [hD]; exact le_mul_of_one_le_right h2n.le hq
      linarith
  · have h := hfar r hr
    have h5 : 0 < (1 + r) ^ (-n) := Real.rpow_pos_of_pos (by linarith) _
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith

lemma finite_near (ξ : Config) (x : Plane) : {y : ξ.1 | dist x y.1 < 1}.Finite := by
  have h := ξ.2 (‖x‖ + 1)
  refine Set.Finite.of_finite_image (f := Subtype.val) (h.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, mem_closedBall_zero_iff.mpr ?_⟩
  have h1 := norm_le_norm_add_norm_sub' y.1 x
  rw [← dist_eq_norm, dist_comm] at h1
  have : dist x y.1 < 1 := hy
  linarith

/-- The interaction of `x` with `ξ` converges if and only if the weighted count is finite. -/
lemma summable_iff (hn : 2 < n) (hm : n < m) (ξ : Config) (x : Plane) :
    (Summable fun y : ξ.1 => Gen.V m n (dist x y.1)) ↔ nb n ξ x ≠ ⊤ := by
  obtain ⟨D, hD, -, hV⟩ := V_bounds hn hm
  have hcof : ∀ᶠ y : ξ.1 in Filter.cofinite, 1 ≤ dist x y.1 := by
    have := (finite_near ξ x).compl_mem_cofinite
    filter_upwards [this] with y hy
    exact not_lt.mp hy
  have hk : ∀ y : ξ.1, kd n (x - y.1) = (1 + dist x y.1) ^ (-n) := fun y => by
    rw [kd, dist_eq_norm]
  have hnb : nb n ξ x ≠ ⊤ ↔ Summable fun y : ξ.1 => kd n (x - y.1) := by
    rw [nb, ξ.lintegral_meas]
    constructor
    · intro h
      exact (ENNReal.summable_toReal h).congr fun y => ENNReal.toReal_ofReal (kd_pos n _).le
    · intro h; exact h.tsum_ofReal_ne_top
  rw [hnb]
  constructor
  · intro h
    refine Summable.of_norm_bounded_eventually h.abs ?_
    filter_upwards [hcof] with y hy
    rw [Real.norm_of_nonneg (kd_pos n _).le, hk]
    exact (hV _ hy).1
  · intro h
    refine Summable.of_norm_bounded_eventually (h.mul_left D) ?_
    filter_upwards [hcof] with y hy
    rw [Real.norm_eq_abs, hk]
    exact (hV _ hy).2

/-- The interaction is at least `-D` times the weighted count. -/
lemma inter_ge (hn : 2 < n) (hm : n < m) {D : ℝ}
    (hD : ∀ r : ℝ, 0 ≤ r → -(D * (1 + r) ^ (-n)) ≤ Gen.V m n r) {ξ : Config} {x : Plane}
    (h : nb n ξ x ≠ ⊤) : -(D * (nb n ξ x).toReal) ≤ ∑' y : ξ.1, Gen.V m n (dist x y.1) := by
  have hV := (summable_iff hn hm ξ x).mpr h
  rw [nb, ξ.lintegral_meas] at h ⊢
  have hs : Summable fun y : ξ.1 => kd n (x - y.1) :=
    (ENNReal.summable_toReal h).congr fun y => ENNReal.toReal_ofReal (kd_pos n _).le
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    tsum_congr fun y : ξ.1 => ENNReal.toReal_ofReal (kd_pos n (x - y.1)).le, ← tsum_mul_left,
    ← tsum_neg]
  refine (hs.mul_left D).neg.tsum_le_tsum (fun y => ?_) hV
  have := hD (dist x y.1) dist_nonneg
  rwa [kd, ← dist_eq_norm]

end LJ.Exp
