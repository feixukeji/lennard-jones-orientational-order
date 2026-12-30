import Orient.Vib.Entropy
import Orient.Vib.Tilt

/-! Finite-dimensional centring at positive mass. No differentiability
of the minimising tilt as a function of the mass will be needed. -/
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory Orient.Couple
open scoped RealInnerProductSpace ENNReal
namespace Orient.Vib

variable {d : ℕ} {K : Vec d → ℝ}

def shifted (K : Vec d → ℝ) (h x : Vec d) := K x - ⟪h,x⟫
def integralZ (K : Vec d → ℝ) : ℝ := ∫ x, exp (-K x)
def probability (K : Vec d → ℝ) :=
  (volume : Measure (Vec d)).withDensity (fun x => ENNReal.ofReal (law K (integralZ K) x))

lemma shifted_smooth (hk : SmoothEnergy K) (h : Vec d) : SmoothEnergy (shifted K h) := by
  rw [show shifted K h = tiltedEnergy K (innerSL ℝ h) 1 by
    funext x; rw [shifted,tiltedEnergy,one_mul,innerSL_apply_apply]]
  exact tilt_smooth hk _ _

lemma gaussian_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Vec d => exp (-t * ‖x‖^2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
  positivity

lemma exp_int (hk : SmoothEnergy K) : Integrable (fun x => exp (-K x)) := by
  obtain ⟨a,c,ha,h⟩ := gaussian_minorant hk
  have := hk.1.continuous
  refine ((gaussian_int ha).const_mul (exp (-c))).mono_nonneg
    (by fun_prop) (.of_forall fun x => (exp_pos _).le) (.of_forall fun x => ?_)
  rw [← exp_add,exp_le_exp]
  linarith [h x]

lemma integralZ_pos (hk : SmoothEnergy K) : 0 < integralZ K := by
  have := hk.1.continuous
  exact integral_pos_of_integrable_nonneg_nonzero (by fun_prop) (exp_int hk)
    (fun _ => (exp_pos _).le) (x := 0) (exp_pos _).ne'

lemma probability_gibbs (hk : SmoothEnergy K) : Boltzmann K (probability K) := by
  have hp := integralZ_pos hk
  refine ⟨⟨?_⟩,integralZ K,hp,rfl⟩
  unfold probability law
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((exp_int hk).div_const _)
      (.of_forall fun x => div_nonneg (exp_pos _).le hp.le),
    integral_div,show (∫ x, exp (-K x)) = integralZ K from rfl,div_self hp.ne',
    ENNReal.ofReal_one]

lemma shift_continuous (hk : SmoothEnergy K) : Continuous fun h => integralZ (shifted K h) := by
  obtain ⟨a,c,ha,h⟩ := gaussian_minorant hk
  have ck := hk.1.continuous
  rw [continuous_iff_continuousAt]
  intro z
  let r := ‖z‖+1
  have a2 := half_pos ha
  have bound := (gaussian_int (d := d) a2).const_mul (exp (r^2/(2*a)-c))
  refine continuousAt_of_dominated (F := fun w x => exp (-shifted K w x))
    (.of_forall fun w => by unfold shifted; fun_prop) ?_ bound
    (.of_forall fun x => by unfold shifted; fun_prop)
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖z‖ < r by unfold r; linarith))] with w hw
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (exp_pos _).le,← exp_add,exp_le_exp,shifted]
  have hi := (real_inner_le_norm w x).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hw) (norm_nonneg _))
  have eq : r*‖x‖-a/2*‖x‖^2 ≤ r^2/(2*a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (r-a*‖x‖)]
  linarith [h x]

lemma upper_quadratic (hk : SmoothEnergy K) :
    ∃ b c : ℝ, 0 < b ∧ ∀ x, K x ≤ b*‖x‖^2+c := by
  obtain ⟨u,hu,g⟩ := taylor_upper hk
  refine ⟨u+1,K 0+‖fderiv ℝ K 0‖^2,by positivity,fun x => ?_⟩
  have h := g 0 x
  rw [zero_add] at h
  have e : fderiv ℝ K 0 x ≤ ‖fderiv ℝ K 0‖*‖x‖ :=
    (le_abs_self _).trans ((fderiv ℝ K 0).le_opNorm x)
  linarith [sq_nonneg (‖fderiv ℝ K 0‖-‖x‖),sq_nonneg ‖x‖,sq_nonneg ‖fderiv ℝ K 0‖]

lemma shift_lower (hk : SmoothEnergy K) {b c : ℝ} (hb : 0 < b)
    (hi : ∀ x, K x ≤ b*‖x‖^2+c) (h : Vec d) :
    exp (‖h‖^2/(4*b)-c) * (π/b)^(Module.finrank ℝ (Vec d)/2:ℝ) ≤
      integralZ (shifted K h) := by
  let u := (2*b)⁻¹ • h
  have i := ((gaussian_int (d := d) hb).comp_sub_right u).const_mul (exp (‖h‖^2/(4*b)-c))
  have h₁ := integral_mono i (exp_int (shifted_smooth hk h)) (by
    intro x
    dsimp only
    rw [← exp_add,exp_le_exp,shifted]
    have e : ‖h‖^2/(4*b)-c + -b*‖x-u‖^2 = -(b*‖x‖^2+c)+⟪h,x⟫ := by
      rw [norm_sub_sq_real,real_inner_comm]
      unfold u
      rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg (by positivity)]
      field_simp
      ring
    rw [e]
    linarith [hi x])
  rw [integral_const_mul,integral_sub_right_eq_self (fun x : Vec d => exp (-b*‖x‖^2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb] at h₁
  exact h₁

theorem tilt_minimum (hk : SmoothEnergy K) :
    ∃ h, ∀ z, integralZ (shifted K h) ≤ integralZ (shifted K z) := by
  obtain ⟨b,c,hb,hi⟩ := upper_quadratic hk
  let g := (π/b)^(Module.finrank ℝ (Vec d)/2:ℝ)
  have hg : 0 < g := by unfold g; positivity
  apply (shift_continuous hk).exists_forall_le_of_isBounded 0
  rw [isBounded_iff_forall_norm_le]
  refine ⟨√((integralZ (shifted K 0)/g + c)*(4*b)),fun z hz => ?_⟩
  have h := (le_div_iff₀ hg).mpr ((shift_lower hk hb hi z).trans hz)
  have e : ‖z‖^2/(4*b) ≤ integralZ (shifted K 0)/g+c := by
    linarith [Real.add_one_le_exp (‖z‖^2/(4*b)-c)]
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (by positivity)).mp e)

lemma shift_mgf (hk : SmoothEnergy K) (v : Vec d) (t : ℝ) :
    mgf (innerSL ℝ v) (probability K) t = integralZ (shifted K (t • v)) / integralZ K := by
  have h := hk.1.continuous
  have hz := integralZ_pos hk
  rw [mgf,probability,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => ENNReal.ofReal (law K (integralZ K) x)) by unfold law; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top),show integralZ (shifted K (t • v)) =
      ∫ x, exp (-shifted K (t • v) x) from rfl,← integral_div]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ law K (integralZ K) x from
    div_nonneg (exp_pos _).le hz.le),law,smul_eq_mul,div_mul_eq_mul_div,← exp_add,
    shifted,real_inner_smul_left,innerSL_apply_apply,neg_sub,sub_eq_neg_add]

def Centered (K : Vec d → ℝ) (h : Vec d) :=
  (∫ x, x ∂probability (shifted K h)) = 0

theorem centered_tilt (hk : SmoothEnergy K) :
    ∃ h, Centered K h ∧ integralZ (shifted K h) ≤ integralZ K := by
  obtain ⟨h,hm⟩ := tilt_minimum hk
  have hh := shifted_smooth hk h
  have hp := probability_gibbs hh
  have hz : shifted K 0 = K := by ext; simp [shifted]
  refine ⟨h,?_,by simpa only [hz] using hm 0⟩
  let P := probability (shifted K h)
  let v := ∫ x, x ∂P
  let A := innerSL ℝ v
  have := hp.1
  have m : IsMinOn (mgf A P) Set.univ 0 := by
    intro t _
    change mgf A P 0 ≤ mgf A P t
    rw [mgf_zero]
    rw [show mgf A P t = _ from shift_mgf hh v t,le_div_iff₀ (integralZ_pos hh),one_mul,
      show shifted (shifted K h) (t • v) = shifted K (h+t • v) by
        ext x; simp only [shifted,inner_add_left]; ring]
    exact hm _
  have t0 : 0 ∈ interior (integrableExpSet A P) := by
    simp [integrableExpSet,P,tilt_integrable hh hp]
  have e := (m.isLocalMin univ_mem).hasDerivAt_eq_zero (hasDerivAt_mgf t0)
  have g : (∫ x, A x ∂P) = 0 :=
    (deriv_mgf_zero t0).symm.trans ((hasDerivAt_mgf t0).deriv.trans e)
  have i : Integrable (fun x => x) P := (gibbs_second hh hp).integrable (by norm_num)
  rw [A.integral_comp_comm i] at g
  change ⟪v,v⟫ = 0 at g
  exact inner_self_eq_zero.mp g

end Orient.Vib
