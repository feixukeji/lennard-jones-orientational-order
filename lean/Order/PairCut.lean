import Order.PairEnds
import Order.PairSummable
import Orient.Vib.Mod.Average

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete FinVol

private lemma hessian_polar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (sm : ContDiff ℝ 2 F) (z u v : E) :
    D₂ F z (u+v) (u+v) - D₂ F z (u-v) (u-v) = 4 * D₂ F z u v := by
  have sym : D₂ F z v u = D₂ F z u v := sm.contDiffAt.isSymmSndFDerivAt (by simp) v u
  simp only [map_add, map_sub, add_apply, sub_apply, sym]
  ring

private lemma pairs_mixed {M : ℕ} {a : Params} {x : ℝ} (m : Margin a x)
    (s : ℝ) (Z U V : Field M) :
    D₂ (pairs a x s) Z U V = ∑ v ∈ offsets s, ∑ i,
      D₂ (pair a (triPoint x v)) (relative i Z v) (relative i U v) (relative i V v) / 2 := by
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  conv_rhs => rw [sum_comm]
  rw [← hessian_polar (pairs_smooth m s), pairs_hessian m, pairs_hessian m]
  simp only [sum_div, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v hv => ?_
  have add : relative i (U+V) v = relative i U v + relative i V v := by
    simpa only [one_smul] using relative_line U V i v 1
  have sub : relative i (U-V) v = relative i U v - relative i V v := by
    simpa only [neg_one_smul, sub_eq_add_neg] using relative_line U V i v (-1)
  have sm : ContDiff ℝ 2 (pair a (triPoint x v)) :=
    (pair_smooth m (tri_le ((offsets_iff _ _).mp hv).1 x)).of_le (by norm_num)
  rw [add, sub, ← sub_div, hessian_polar sm, mul_div_assoc]

private lemma pair_error {F : Plane → ℝ} (sm : ContDiff ℝ 2 F)
    {B r L a b : ℝ} (hb : 0 < B) (hr : 0 < r) (hl : 1 ≤ L) (osc : |a-b| ≤ r*L)
    (z u v : Plane) (bound : ∀ w, |D₂ F z w w| ≤ B/L^8*‖w‖^2) :
    D₂ F z (a • u - b • v) (a • u - b • v) / 2 -
      D₂ F z (u-v) (a • a • u - b • b • v) / 2 ≤
      4*B*r^2*(L^4)⁻¹ * (‖u‖^2 + ‖v‖^2) / 2 := by
  have sym : D₂ F z v u = D₂ F z u v := sm.contDiffAt.isSymmSndFDerivAt (by simp) v u
  have err : D₂ F z (a • u - b • v) (a • u - b • v) -
      D₂ F z (u-v) (a • a • u - b • b • v) = (a-b)^2 * D₂ F z u v := by
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, sym]
    ring
  have p := (abs_sub _ _).trans (add_le_add (bound (u+v)) (bound (u-v)))
  rw [hessian_polar sm, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), ← mul_add,
    parallelogram_law_with_norm ℝ] at p
  have cross : D₂ F z u v ≤ B/L^8 * (‖u‖^2 + ‖v‖^2) := by
    linarith only [p, le_abs_self (D₂ F z u v), abs_nonneg (D₂ F z u v)]
  have scale : (a-b)^2 * (B/L^8) ≤ 4*B*r^2*(L^4)⁻¹ := by
    have lp := zero_lt_one.trans_le hl
    have jump := pow_le_pow_left₀ (abs_nonneg _) osc 2
    rw [sq_abs] at jump
    refine (mul_le_mul_of_nonneg_right jump (by positivity : 0 ≤ B/L^8)).trans ?_
    field_simp
    linarith only [one_le_pow₀ hl (n := 2)]
  rw [← sub_div, err]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (mul_le_mul_of_nonneg_left cross (sq_nonneg (a-b))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right scale (by positivity)

open MeasureTheory in
private lemma average_cut {M : ℕ} {F : Field M → ℝ} (sm : ContDiff ℝ 2 F)
    (X Y U V T : Field M) {C : ℝ} (h : ∀ Z, D₂ F Z U U - D₂ F Z V T ≤ C) :
    avgH F X Y U U ≤ avgH F X Y V T + C := by
  have cont (u v : Field M) : Continuous fun t => D₂ F (line X Y t) u v :=
    ((((sm.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp
      (by unfold line; fun_prop : Continuous (line X Y))).clm_apply continuous_const).clm_apply
        continuous_const
  have c : (∫ _ in Set.Icc (0:ℝ) 1, C) = C := by simp [volume_real_Icc]
  rw [← sub_le_iff_le_add', avgH_apply sm, avgH_apply sm,
    ← integral_sub (cont U U).integrableOn_Icc (cont V T).integrableOn_Icc]
  exact (integral_mono ((cont U U).sub (cont V T)).integrableOn_Icc
    continuous_const.integrableOn_Icc (fun t => h (line X Y t))).trans_eq c

theorem pair_cut {M : ℕ} {a : Params} {x B : ℝ} (m : Margin a x)
    (hb : 0 < B)
    (bound : ∀ v : Lattice, v ≠ 0 → ∀ q u,
      |D₂ (pair a (triPoint x v)) q u u| ≤ B/‖pt v‖^8*‖u‖^2)
    (X Y : Field M) (ζ : Sites M → ℝ) (hm : 0 < M) {s r : ℝ} (hr : 0 < r)
    (osc : ∀ i : Sites M, ∀ v ∈ offsets s,
      |ζ (translation hm v i)-ζ i| ≤ r*‖pt v‖) :
    let H := avgH (pairs a x s) X Y
    let W := X-Y
    H (ζ • W) (ζ • W) ≤ H W (ζ • ζ • W) +
      4*B*r^2*(∑ v ∈ offsets s, (‖pt v‖^4)⁻¹)*squares W := by
  intro H W
  refine average_cut (pairs_smooth m s) X Y (ζ • W) W (ζ • ζ • W) ?_
  intro Z
  rw [pairs_mixed m, pairs_mixed m, ← sum_sub_distrib, mul_sum, sum_mul]
  refine sum_le_sum fun v hv => ?_
  have ne := ((offsets_iff _ _).mp hv).1
  have sm : ContDiff ℝ 2 (pair a (triPoint x v)) :=
    (pair_smooth m (tri_le ne x)).of_le (by norm_num)
  rw [← sum_sub_distrib]
  refine le_trans (b := ∑ i, 4*B*r^2*(‖pt v‖^4)⁻¹ *
    (‖W (translation hm v i)‖^2 + ‖W i‖^2) / 2) (sum_le_sum ?_) ?_
  · intro i _
    have err := pair_error sm hb hr (tri_le ne 1) (osc i v hv) (relative i Z v)
      (W (translation hm v i)) (W i) (bound v ne _)
    simpa only [relative, reindex hm, Pi.smul_apply'] using err
  · have shift : ∑ i, ‖W (translation hm v i)‖^2 = squares W :=
      Equiv.sum_comp (translation hm v) (fun i => ‖W i‖^2)
    rw [← sum_div, ← mul_sum, sum_add_distrib, shift]
    exact le_of_eq (by unfold squares; ring)

end Orient.Vib.Mod
