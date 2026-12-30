import Orient.Couple.Moments
import Mathlib.Probability.Moments.SubGaussian

/-! Appendix B. Linear tilting does not change the Hessian. The variance
bound under every tilt yields a sub-Gaussian estimate with the same
quadratic proxy as Brascamp–Lieb. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real Orient.Couple
open scoped NNReal ENNReal
namespace Orient.Vib

variable {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}

def tiltedEnergy (K : Vec d → ℝ) (A : Vec d →L[ℝ] ℝ) (t : ℝ) :=
  fun u => K u-t*A u

lemma tilt_hess (hk : SmoothEnergy K) (A : Vec d →L[ℝ] ℝ) (t : ℝ) (x : Vec d) :
    fderiv ℝ (fderiv ℝ (tiltedEnergy K A t)) x = fderiv ℝ (fderiv ℝ K) x := by
  have e : fderiv ℝ (tiltedEnergy K A t) = fun v => fderiv ℝ K v - t • A := by
    funext v
    exact ((hk.1.differentiable (by norm_num) v).hasFDerivAt.sub
      (t • A).hasFDerivAt).fderiv
  rw [e,fderiv_sub_const]

lemma tilt_smooth (hk : SmoothEnergy K) (A : Vec d →L[ℝ] ℝ) (t : ℝ) :
    SmoothEnergy (tiltedEnergy K A t) := by
  obtain ⟨a,b,ha,h⟩ := hk.2
  refine ⟨hk.1.sub (contDiff_const.mul A.contDiff),a,b,ha,?_⟩
  intro x v
  rw [tilt_hess hk]
  exact h x v

lemma tilt_integrable (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (A : Vec d →L[ℝ] ℝ) (t : ℝ) : Integrable (fun x => exp (t*A x)) P := by
  obtain ⟨a,c,ha,h⟩ := gaussian_minorant hk
  let D := (‖t • A‖^2/a-c)/2
  refine ((exp_moment hk hp).const_mul (exp D)).mono_nonneg (by fun_prop)
    (.of_forall fun x => (exp_pos _).le) (.of_forall fun x => ?_)
  rw [← exp_add,exp_le_exp]
  have w : t*A x ≤ ‖t • A‖ * ‖x‖ := (le_abs_self _).trans ((t • A).le_opNorm x)
  have b : 2*‖t • A‖*‖x‖-a*‖x‖^2 ≤ ‖t • A‖^2/a := by
    rw [le_div_iff₀ ha]
    linarith [sq_nonneg (‖t • A‖-a*‖x‖)]
  unfold D
  linarith [h x]

lemma tilt_law (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (A : Vec d →L[ℝ] ℝ) (t : ℝ) :
    Boltzmann (tiltedEnergy K A t) (P.tilted (fun x => t*A x)) := by
  have := hp.1
  have hi := tilt_integrable hk hp A t
  have q := mgf_pos (X := A) hi
  obtain ⟨Z,hz,e⟩ := hp.2
  refine ⟨isProbabilityMeasure_tilted hi,Z*mgf A P t,mul_pos hz q,?_⟩
  let f := fun x => ENNReal.ofReal (exp (-K x)/Z)
  let g := fun x => ENNReal.ofReal (exp (t*A x)/mgf A P t)
  have m := hk.1.continuous
  have b : Measurable f := by unfold f; fun_prop
  have v : Measurable g := by unfold g; fun_prop
  change P.withDensity g = _
  conv_lhs => lhs; rw [e]
  rw [← withDensity_mul volume b v]
  congr 1
  funext x
  rw [Pi.mul_apply]
  unfold f g tiltedEnergy
  rw [← ENNReal.ofReal_mul (by positivity),div_mul_div_comm,← exp_add]
  congr 3
  ring

lemma tilted_variance (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (A : Vec d →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x v, (A v)^2 ≤ c*fderiv ℝ (fderiv ℝ K) x v v) (t : ℝ) :
    iteratedDeriv 2 (cgf A P) t ≤ c := by
  have p := tilt_law hk hp A t
  have := p.1
  have ht : t ∈ interior (integrableExpSet A P) := by
    simp [integrableExpSet,tilt_integrable hk hp A]
  have w := bl d _ (tilt_smooth hk A t) _ p A A.contDiff
    (by simpa using memLp_tilted_mul ht 2) (fun _ => c) (integrable_const _)
    (fun x v => by rw [A.fderiv,tilt_hess hk]; exact h x v) (fun _ => hc)
  rw [← variance_tilted_mul ht,variance_eq_integral A.continuous.measurable.aemeasurable]
  simpa using w

private lemma mgf_positive (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (A : Vec d →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x v, (A v)^2 ≤ c*fderiv ℝ (fderiv ℝ K) x v v)
    (mean : (∫ x, A x ∂P) = 0) {t : ℝ} (ht : 0 < t) :
    mgf A P t ≤ exp (c*t^2/2) := by
  have := hp.1
  have w : Icc 0 t ⊆ interior (integrableExpSet A P) := by
    simp [integrableExpSet,tilt_integrable hk hp A]
  obtain ⟨u,_,e⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht mean w
  rw [← exp_cgf (tilt_integrable hk hp A t),exp_le_exp,e]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tilted_variance bl hk hp A hc h u) (sq_nonneg _))
    (by norm_num)

theorem linear_concentration (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (A : Vec d →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x v, (A v)^2 ≤ c*fderiv ℝ (fderiv ℝ K) x v v)
    (mean : (∫ x, A x ∂P) = 0) :
    HasSubgaussianMGF A ⟨c,hc⟩ P := by
  have := hp.1
  refine ⟨tilt_integrable hk hp A,fun t => ?_⟩
  rcases lt_trichotomy 0 t with a|a|a
  · exact mgf_positive bl hk hp A hc h mean a
  · simp [← a]
  · have w := mgf_positive bl hk hp (-A) hc
      (by simpa using h) (by simp [integral_neg,mean]) (neg_pos.mpr a)
    simpa [mgf] using! w

theorem linear_tail (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (A : Vec d →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x v, (A v)^2 ≤ c*fderiv ℝ (fderiv ℝ K) x v v)
    (mean : (∫ x, A x ∂P) = 0) {s : ℝ} (hs : 0 ≤ s) :
    P.real {x | s ≤ |A x|} ≤ 2*exp (-s^2/(2*c)) := by
  have := hp.1
  have g := linear_concentration bl hk hp A hc h mean
  rw [show {x | s ≤ |A x|} = {x | s ≤ A x} ∪ {x | s ≤ -A x} by
    ext x; simp [abs_eq_max_neg,le_max_iff],two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (g.measure_ge_le hs) (g.neg.measure_ge_le hs))

end Orient.Vib
