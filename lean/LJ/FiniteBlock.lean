import LJ.Certificate
import LJ.Reduction

/-!
# `Certificate.bijective` from a finite block

With the (crude) kernel bounds already available in `OAI/Analysis/PlanarPacking`, invertibility
of the interpolation operator follows from the invertibility of its truncation to the nodes
`≤ M`, with an explicit smallness condition.  Only finitely many matrix entries then need to be
enclosed numerically.
-/

namespace LJ

open OAI.SharpPlanar (Node X S Scoords)

lemma X_norm_tsum (x : X) : ‖x‖ = ∑' ni : Node × Bool, |x ni| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs]

lemma X_abs_summable (x : X) : Summable (fun ni : Node × Bool => |x ni|) :=
  OAI.SharpPlanar.X_summable x

lemma memℓp_of_abs_le (x : X) (y : Node × Bool → ℝ) (h : ∀ ni, |y ni| ≤ |x ni|) : Memℓp y 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h (X_abs_summable x)

/-- Coordinate truncation to the nodes `≤ M`. -/
def truncFun (M : ℕ) (x : X) (ni : Node × Bool) : ℝ := if ni.1.val ≤ M then x ni else 0

lemma abs_truncFun_le (M : ℕ) (x : X) (ni : Node × Bool) : |truncFun M x ni| ≤ |x ni| := by
  unfold truncFun; split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

noncomputable def truncLin (M : ℕ) : X →ₗ[ℝ] X where
  toFun x := ⟨truncFun M x, memℓp_of_abs_le x _ (abs_truncFun_le M x)⟩
  map_add' x y := lp.ext (funext fun ni => by
    change truncFun M (x + y) ni = truncFun M x ni + truncFun M y ni
    unfold truncFun
    split <;> simp)
  map_smul' r x := lp.ext (funext fun ni => by
    change truncFun M (r • x) ni = r * truncFun M x ni
    unfold truncFun
    split <;> simp)

lemma norm_le_of_abs_le (x y : X) (h : ∀ ni, |y ni| ≤ |x ni|) : ‖y‖ ≤ ‖x‖ := by
  rw [X_norm_tsum, X_norm_tsum]
  exact (X_abs_summable y).tsum_le_tsum h (X_abs_summable x)

noncomputable def trunc (M : ℕ) : X →L[ℝ] X :=
  (truncLin M).mkContinuous 1 (fun x => by
    rw [one_mul]; exact norm_le_of_abs_le x _ (abs_truncFun_le M x))

lemma trunc_apply (M : ℕ) (x : X) (ni : Node × Bool) : trunc M x ni = truncFun M x ni := rfl

/-- `T(x₁, x₂) = (S x₂, S x₁)`, so that `sys = 1 - T`. -/
noncomputable def Top : X × X →L[ℝ] X × X :=
  (S.comp (ContinuousLinearMap.snd ℝ X X)).prod (S.comp (ContinuousLinearMap.fst ℝ X X))

noncomputable def Pop (M : ℕ) : X × X →L[ℝ] X × X := (trunc M).prodMap (trunc M)

lemma Top_apply (x : X × X) : Top x = (S x.2, S x.1) := rfl
lemma Pop_apply (M : ℕ) (x : X × X) : Pop M x = (trunc M x.1, trunc M x.2) := rfl

/-- Kernel envelope summed over the nodes beyond `M`. -/
noncomputable def tailSum (M : ℕ) : ℝ :=
  ∑' ni : Node × Bool, if ni.1.val ≤ M then 0 else
    (OAI.SharpPlanar.kernelEnvelope 0 ni.1.val + OAI.SharpPlanar.kernelEnvelope 1 ni.1.val)

/-- The tail norm bound `δ`. -/
noncomputable def tailBound (M : ℕ) : ℝ :=
  OAI.SharpPlanar.allNodeWeight * OAI.SharpPlanar.densityBound * tailSum M

lemma env_nonneg (ni : Node × Bool) :
    0 ≤ OAI.SharpPlanar.kernelEnvelope 0 ni.1.val + OAI.SharpPlanar.kernelEnvelope 1 ni.1.val :=
  add_nonneg (OAI.SharpPlanar.kernelEnvelope_nonneg _ _) (OAI.SharpPlanar.kernelEnvelope_nonneg _ _)

lemma summable_tail (M : ℕ) : Summable (fun ni : Node × Bool => if ni.1.val ≤ M then (0 : ℝ) else
    (OAI.SharpPlanar.kernelEnvelope 0 ni.1.val + OAI.SharpPlanar.kernelEnvelope 1 ni.1.val)) := by
  refine Summable.of_nonneg_of_le (fun ni => ?_) (fun ni => ?_)
    OAI.SharpPlanar.pairEnvelope_summable
  · split
    · exact le_rfl
    · exact env_nonneg ni
  · split
    · exact env_nonneg ni
    · exact le_rfl

lemma tailBound_nonneg (M : ℕ) : 0 ≤ tailBound M := by
  refine mul_nonneg (mul_nonneg OAI.SharpPlanar.allNodeWeight_nonneg
    OAI.SharpPlanar.densityBound_nonneg) (tsum_nonneg fun ni => ?_)
  split
  · exact le_rfl
  · exact env_nonneg ni

lemma norm_S_tail (M : ℕ) (y : X) : ‖S y - trunc M (S y)‖ ≤ tailBound M * ‖y‖ := by
  rw [X_norm_tsum]
  have h : ∀ ni : Node × Bool, |(S y - trunc M (S y)) ni| ≤
      (OAI.SharpPlanar.allNodeWeight * OAI.SharpPlanar.densityBound * ‖y‖) *
        (if ni.1.val ≤ M then (0 : ℝ) else
          (OAI.SharpPlanar.kernelEnvelope 0 ni.1.val +
            OAI.SharpPlanar.kernelEnvelope 1 ni.1.val)) := by
    intro ni
    have he : (S y - trunc M (S y)) ni = S y ni - truncFun M (S y) ni := rfl
    rw [he]
    unfold truncFun
    split
    · rw [sub_self, abs_zero, mul_zero]
    · rw [sub_zero, OAI.SharpPlanar.S_apply]
      exact OAI.SharpPlanar.Scoords_bound y ni
  refine ((X_abs_summable _).tsum_le_tsum h ((summable_tail M).mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  unfold tailBound tailSum
  ring

/-- Invertibility of `sys` follows from invertibility of the finite block. -/
theorem sys_bijective_of_finite_block (M : ℕ) (V : X × X →L[ℝ] X × X)
    (hV1 : ∀ x, V x - Pop M (Top (Pop M (V x))) = x)
    (hV2 : ∀ x, V (x - Pop M (Top (Pop M x))) = x)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ‖V‖ ≤ Λ)
    (hsmall : (1 + Λ * (1 + OAI.SharpPlanar.Sbound)) * tailBound M < 1) :
    Function.Bijective sys := by
  have hPP : ∀ x, Pop M (Pop M x) = Pop M x := by
    intro x
    have h : ∀ y : X, trunc M (trunc M y) = trunc M y := by
      intro y
      refine lp.ext (funext fun ni => ?_)
      change truncFun M (trunc M y) ni = truncFun M y ni
      unfold truncFun
      split
      · rename_i h
        change truncFun M y ni = y ni
        unfold truncFun; rw [if_pos h]
      · rfl
    simp only [Pop_apply, h]
  have hPc : ∀ x, ‖Pop M x‖ ≤ ‖x‖ := by
    intro x
    exact max_le_max (norm_le_of_abs_le x.1 _ (abs_truncFun_le M x.1))
      (norm_le_of_abs_le x.2 _ (abs_truncFun_le M x.2))
  have hQ : ∀ y : X, ‖y - trunc M y‖ ≤ ‖y‖ := by
    intro y
    refine norm_le_of_abs_le y _ (fun ni => ?_)
    have he : (y - trunc M y) ni = y ni - truncFun M y ni := rfl
    rw [he]
    unfold truncFun
    split
    · rw [sub_self, abs_zero]; exact abs_nonneg _
    · rw [sub_zero]
  have hQc : ∀ x, ‖x - Pop M x‖ ≤ ‖x‖ := fun x => max_le_max (hQ x.1) (hQ x.2)
  have hδ : ∀ x, ‖Top x - Pop M (Top x)‖ ≤ tailBound M * ‖x‖ := by
    intro x
    refine max_le ?_ ?_
    · exact (norm_S_tail M x.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le x) (tailBound_nonneg M))
    · exact (norm_S_tail M x.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) (tailBound_nonneg M))
  have hκ : ‖Top‖ ≤ OAI.SharpPlanar.Sbound := by
    refine ContinuousLinearMap.opNorm_le_bound _ OAI.SharpPlanar.Sbound_nonneg (fun x => ?_)
    refine max_le ?_ ?_
    · exact (OAI.SharpPlanar.Slinear_bound x.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le x) OAI.SharpPlanar.Sbound_nonneg)
    · exact (OAI.SharpPlanar.Slinear_bound x.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) OAI.SharpPlanar.Sbound_nonneg)
  exact bijective_one_sub_of_finite_block Top (Pop M) hPP hPc hQc V hV1 hV2 hΛ0 hΛ hδ
    (tailBound_nonneg M) hκ hsmall

end LJ
