import Order.RotationLayer

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t B : ℝ} {a : Params}
    {G : Net b p y l q} {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}

lemma gradient_variance (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    {f : InputVec b → ℝ} (sm : ContDiff ℝ 1 f) (sq : MemLp f 2 (probability (P.energy t)))
    (hb : 0 ≤ B)
    (dual : ∀ x v, (fderiv ℝ f x v)^2 ≤ B*G.gradient false ((flatten b).symm v)) :
    varianceCost (probability (P.energy t)) f ≤ B/c := by
  have hp := probability_gibbs (P.regular ht)
  have := hp.1
  have est (x v) : (fderiv ℝ f x v)^2 ≤ B/c*Mod.D₂ (P.energy t) x v v := by
    have lower := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖v‖^2)).trans
      (lattice_lower bound hc hC P ht x v)
    refine (dual x v).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left lower (div_nonneg hb hc.le)))
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  simpa only [varianceCost,integral_const,probReal_univ,one_smul] using
    brascampLieb _ _ (P.regular ht) _ hp f sm sq (fun _ => B/c)
      (integrable_const _) est (fun _ => div_nonneg hb hc.le)

lemma rotation_product {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} {X Y W R : ℝ} (hr : 0 < R) (hw : 0 ≤ W)
    (x : Budget μ (fun z => f z^2) X) (y : Budget μ (fun z => g z^2) Y)
    (hm : AEStronglyMeasurable h μ) (dom : ∀ z, |h z| ≤ W*f z*g z) :
    Integrable h μ ∧ |∫ z, h z ∂μ| ≤ W*(R*Y+X/R) := by
  have pay := ((y.mul hr.le).add (x.mul (by positivity : 0 ≤ R⁻¹))).mul hw
  have le (z) : ‖h z‖ ≤ W*(R*g z^2+R⁻¹*f z^2) := by
    rw [Real.norm_eq_abs]
    refine (dom z).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hw
    apply le_of_mul_le_mul_left _ hr
    rw [mul_add,mul_inv_cancel_left₀ hr.ne']
    linarith only [sq_nonneg (R*g z-f z),sq_nonneg (R*g z+f z)]
  have int := pay.1.mono' hm (.of_forall le)
  rw [← Real.norm_eq_abs]
  refine ⟨int,(norm_integral_le_integral_norm h).trans ?_⟩
  rw [div_eq_inv_mul X]
  exact (integral_mono int.norm pay.1 le).trans pay.2

lemma rotation_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {Y W R : ℝ} (hr : 0 < R) (hw : 0 ≤ W)
    (g : Ω → ℝ) (fee : Budget μ g Y)
    (hm : AEStronglyMeasurable f μ) (dom : ∀ z, |f z| ≤ W*√(g z)) (nn : ∀ z, 0 ≤ g z) :
    Integrable f μ ∧ |∫ z, f z ∂μ| ≤ W*(R*Y+1/R) := by
  have one : Budget μ (fun _ => (1:ℝ)^2) 1 := ⟨integrable_const _,by simp⟩
  apply rotation_product (g := fun z => √(g z)) hr hw one
  · simpa only [fun z => sq_sqrt (nn z)] using fee
  · exact hm
  simpa only [mul_one] using dom

end Orient.Vib.Pinned.Net
