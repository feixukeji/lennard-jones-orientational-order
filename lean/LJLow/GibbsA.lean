import LJLocal.GibbsSecond
import LJLow.StatementGibbs
import LJLow.WallsU
import LJLow.ProofPer

/-!
# Gibbs states for general exponents: finiteness of the second moments

The arguments of `LJLocal/GibbsConf.lean`, `GibbsSecond.lean` for the potential with the exponents `(m, n)`: the decay function is
`dcy q`, `q = (n + 2) / 2 > 2`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace LJ.Low.GB

open LJ LJ.Local LJ.LowStatement

/-! ### Decay -/

lemma dcy_near {r : ℝ} (hr : 0 ≤ r) {u v : Plane} (h : ‖u - v‖ ≤ 1) : dcy r u ≤ 2 ^ r * dcy r v := by
  have h1 := dcy_shift hr (u - v) (-v)
  rw [sub_neg_eq_add, sub_add_cancel, dcy_neg] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hr) (dcy_pos _ _).le)

lemma measurable_dcy (r : ℝ) : Measurable (dcy r) := by
  unfold dcy
  exact (measurable_const.add measurable_norm).pow_const _

lemma summable_dcy_int {q : ℝ} (hq : 2 < q) : Summable fun r : ℤ × ℤ => dcy q (intPt r) := by
  have h := (summable_dcy_zero (ℓ := 1) one_pos hq).mul_left (2 ^ q)
  refine Summable.of_nonneg_of_le (fun _ => (dcy_pos _ _).le) (fun r => ?_) h
  have h1 : ‖triPoint 1 r‖ ≤ 2 * ‖intPt r‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_triPoint_sq, hexNat_cast, norm_intPt_sq]
    nlinarith [sq_nonneg ((r.1 : ℝ) - r.2), sq_nonneg (r.1 : ℝ), sq_nonneg (r.2 : ℝ)]
  unfold dcy
  have h2 : (1 + ‖triPoint 1 r‖) / 2 ≤ 1 + ‖intPt r‖ := by linarith
  have h3 := Real.rpow_le_rpow_of_nonpos (show 0 < (1 + ‖triPoint 1 r‖) / 2 by positivity) h2 (show -q ≤ 0 by linarith)
  refine h3.trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

lemma dcy_smul_le {q : ℝ} (hq : 0 ≤ q) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (v : Plane) : dcy q (s • v) ≤ s ^ (-q) * dcy q v := by
  unfold dcy
  rw [← Real.mul_rpow hs.le (by positivity), norm_smul, Real.norm_of_nonneg hs.le]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  linarith

section grid
variable {q : ℝ} (hq : 2 < q)

/-- Weights of the grid squares. -/
noncomputable def psi (q s : ℝ) (r : ℤ × ℤ) : ℝ≥0∞ := ENNReal.ofReal (dcy q (s • intPt r))

/-- The sum of the weights. -/
noncomputable def gPsi (q s : ℝ) : ℝ≥0∞ := ∑' r, psi q s r

/-- `∑ ψ_r n_r²`. -/
noncomputable def gPhi (q s : ℝ) (ξ : Config) : ℝ≥0∞ := ∑' r, psi q s r * gridN s ξ r ^ 2

include hq in
lemma summable_grid {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : Summable fun r : ℤ × ℤ => dcy q (s • intPt r) :=
  Summable.of_nonneg_of_le (fun _ => (dcy_pos _ _).le) (fun r => dcy_smul_le (by linarith) hs hs1 (intPt r)) ((summable_dcy_int hq).mul_left _)

include hq in
lemma gPsi_ne_top {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : gPsi q s ≠ ⊤ := (summable_grid hq hs hs1).tsum_ofReal_ne_top

lemma gPsi_ne_zero (q s : ℝ) : gPsi q s ≠ 0 := by
  intro h
  have h1 := ENNReal.tsum_eq_zero.mp h 0
  unfold psi at h1
  rw [ENNReal.ofReal_eq_zero] at h1
  exact absurd (dcy_pos q (s • intPt 0)) (not_lt.mpr h1)

include hq in
lemma gPsi_toReal_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : (gPsi q s).toReal ≤ s ^ (-q) * ∑' r : ℤ × ℤ, dcy q (intPt r) := by
  unfold gPsi psi
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, tsum_congr fun r : ℤ × ℤ => ENNReal.toReal_ofReal (dcy_pos q (s • intPt r)).le,
    ← tsum_mul_left]
  exact (summable_grid hq hs hs1).tsum_le_tsum (fun r => dcy_smul_le (by linarith) hs hs1 (intPt r)) ((summable_dcy_int hq).mul_left _)

lemma measurable_gPhi (q s : ℝ) : Measurable (gPhi q s) := Measurable.tsum fun r => ((measurable_gridN s r).pow_const 2).const_mul _

lemma mul_grid_le (q s : ℝ) (ξ : Config) (k : ℝ≥0∞) : 2 * (k * ∑' r, psi q s r * gridN s ξ r) ≤ gPsi q s * k ^ 2 + gPhi q s ξ := by
  unfold gPsi gPhi
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  calc 2 * (k * (psi q s r * gridN s ξ r)) = psi q s r * (2 * (k * gridN s ξ r)) := by ring
    _ ≤ psi q s r * (k ^ 2 + gridN s ξ r ^ 2) := mul_le_mul_right (ennreal_two_mul_le _ _) _
    _ = _ := by ring

end grid

/-! ### The attraction -/

/-- The attraction of `x` by the points of `ξ` is at most this. -/
noncomputable def nbr (D n : ℝ) (ξ : Config) (x : Plane) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (D * dcy n (x - y)) ∂ξ.meas

lemma measurable_nbr (D n : ℝ) : Measurable (Function.uncurry (nbr D n)) := by
  refine Config.measurable_lintegral (α := Config × Plane) (c := Prod.fst) (f := fun p y => ENNReal.ofReal (D * dcy n (p.2 - y))) measurable_fst ?_
  exact (((measurable_dcy n).comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).const_mul D).ennreal_ofReal

/-- The lower bound for the potential. -/
lemma V_ge {m n : ℝ} (hn : 2 < n) (hm : n < m) : ∃ D : ℝ, 0 < D ∧ ∀ v : Plane, -(D * dcy n v) ≤ Gen.V m n ‖v‖ := by
  obtain ⟨C, hC, h⟩ := V_ge_dcy hn hm
  refine ⟨C + 1, by positivity, fun v => ?_⟩
  have h0 := dcy_pos n v
  have h1 := h v
  rw [add_mul]; linarith

end LJ.Low.GB