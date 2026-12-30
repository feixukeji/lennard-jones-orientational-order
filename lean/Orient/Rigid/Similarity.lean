import Orient.Rigid.Energy
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Change of variables for one and the same rigidity constant. Conjugating
the derivative by a rotation fixes every planar rotation. -/
open MeasureTheory LJ LJ.Local Set
noncomputable section
namespace Orient.Rigid

private def sim (a : Plane) (r θ : ℝ) (x : Plane) := a + r • rotP θ x

private def pull (a : Plane) (r θ : ℝ) (f : Plane → Plane) : Plane → Plane :=
  (rotP θ).symm.toContinuousLinearEquiv ∘ (r⁻¹ • (f ∘ sim a r θ))

private lemma norm_conj (θ : ℝ) (A : Op) :
    ‖(rotP θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (A.comp (Q θ))‖ =
    ‖A‖ := by
  let B := (rotP θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (A.comp (Q θ))
  have h (v : Plane) : ‖B v‖ = ‖A (rotP θ v)‖ := (rotP θ).symm.norm_map _
  apply le_antisymm
  · apply B.opNorm_le_bound (norm_nonneg _)
    intro x
    rw [h]
    simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (rotP θ x)
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro x
    have := B.le_opNorm ((rotP θ).symm x)
    rwa [h, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at this

private lemma rot_comm (a b : ℝ) (x : Plane) :
    rotP a (rotP b x) = rotP b (rotP a x) := by
  ext i
  fin_cases i <;> simp [rotP_apply0, rotP_apply1] <;> ring

private lemma pull_deriv (a : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) (f : Plane → Plane)
    (x : Plane) :
    fderiv ℝ (pull a r θ f) x = (rotP θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((fderiv ℝ f (sim a r θ x)).comp (Q θ)) := by
  let g (v : Plane) := f (a + v)
  have h : f ∘ sim a r θ = (fun v => g (r • v)) ∘ (rotP θ).toContinuousLinearEquiv := rfl
  unfold pull
  rw [ContinuousLinearEquiv.comp_fderiv, fderiv_const_smul_field, Pi.smul_apply, h,
    ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_smul]
  unfold g
  rw [fderiv_comp_add_left]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change r⁻¹ • (r • fderiv ℝ f (sim a r θ x) (rotP θ v)) = _
  rw [inv_smul_smul₀ hr.ne']
  rfl

private lemma pull_loss (a : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) (f : Plane → Plane)
    (φ : ℝ) (x : Plane) : loss (pull a r θ f) φ x = loss f φ (sim a r θ x) := by
  unfold loss
  rw [pull_deriv a hr, ← norm_conj θ (fderiv ℝ f _ - Q φ)]
  congr 2
  apply ContinuousLinearMap.ext
  intro v
  change (rotP θ).symm (fderiv ℝ f _ (rotP θ v)) - rotP φ v =
    (rotP θ).symm (fderiv ℝ f _ (rotP θ v) - rotP φ (rotP θ v))
  rw [map_sub, rot_comm φ θ, LinearIsometryEquiv.symm_apply_apply]

private lemma pull_energy (a : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) (f : Plane → Plane)
    (x : Plane) : energy (pull a r θ f) x = energy f (sim a r θ x) :=
  iInf_congr fun φ => pull_loss a hr θ f φ x

private lemma sim_integral (a : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    {D : Set Plane} (hd : MeasurableSet D) (g : Plane → ℝ) :
    (∫ x in dilation a r θ D, g x) =
      |(r • Q θ).det| * ∫ x in D, g (sim a r θ x) := by
  have d (x : Plane) : HasFDerivAt (sim a r θ) (r • Q θ) x :=
    ((Q θ).hasFDerivAt.const_smul r).const_add a
  have inj : Function.Injective (sim a r θ) := by
    intro x y h
    exact (rotP θ).injective (smul_right_injective Plane hr.ne' (add_left_cancel h))
  exact (integral_image_eq_integral_abs_det_fderiv_smul volume hd
    (fun x _ => (d x).hasFDerivWithinAt) inj.injOn g).trans (integral_const_mul _ _)

theorem similar {C : ℝ} {D : Set Plane} (hd : MeasurableSet D) (h : Estimate D C)
    (a : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) : Estimate (dilation a r θ D) C := by
  rintro f ⟨K,hf⟩
  have hs := (LipschitzWith.const a).add (r • Q θ).lipschitzWith
  have hg := hf.comp hs.lipschitzOnWith (s := D) (fun _ hx => mem_image_of_mem _ hx)
  have hj := (r⁻¹ • ContinuousLinearMap.id ℝ Plane).lipschitzWith.comp_lipschitzOnWith hg
  obtain ⟨φ,hφ⟩ := h (pull a r θ f) ⟨_, (rotP θ).symm.isometry.lipschitzWith.comp_lipschitzOnWith hj⟩
  refine ⟨φ, ?_⟩
  rw [sim_integral a hr θ hd, sim_integral a hr θ hd, mul_left_comm C]
  simp_rw [pull_loss a hr θ, pull_energy a hr θ] at hφ
  exact mul_le_mul_of_nonneg_left hφ (abs_nonneg _)

end Orient.Rigid
