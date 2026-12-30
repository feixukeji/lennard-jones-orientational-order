import Orient.Couple.Moments
import Orient.Couple.Transport

/-! Appendix C: the entropy tangent inequality for the smooth regularized
law. The interpolating measures need no density formula beyond `HasEntropy`. -/
noncomputable section
open MeasureTheory Set Filter Topology Orient.Couple
open scoped ENNReal
namespace Orient.Vib

variable {d : ℕ} {K : Vec d → ℝ} {P Q : Measure (Vec d)}
    {H Z : ℝ} {J : Measure (Vec d × Vec d)}

lemma integrable_energy [IsProbabilityMeasure Q] (hk : SmoothEnergy K)
    (hq : MemLp id 2 Q) : Integrable K Q := by
  obtain ⟨a,c,ha,lo⟩ := gaussian_minorant hk
  obtain ⟨b,_,hi⟩ := taylor_upper hk
  let A := fderiv ℝ K 0
  have sq : Integrable (fun u => ‖u‖^2) Q := hq.norm.integrable_sq
  have lin : Integrable (fun u => ‖A‖ * ‖u‖) Q :=
    (hq.norm.integrable (by norm_num)).const_mul _
  refine integrable_between hk.1.continuous.measurable (integrable_const c)
    (((integrable_const (K 0)).add lin).add (sq.const_mul b)) ?_
  refine .of_forall fun x => ?_
  have r := hi 0 x
  rw [zero_add] at r
  have e : A x ≤ ‖A‖ * ‖x‖ := (le_abs_self _).trans (A.le_opNorm x)
  exact ⟨(le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _))).trans (lo x),
    r.trans (add_le_add_left (add_le_add_right e _) _)⟩

lemma gibbs_second (hk : SmoothEnergy K) (hp : Boltzmann K P) : MemLp id 2 P := by
  have := hp.1
  obtain ⟨a,c,ha,lo⟩ := gaussian_minorant hk
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
  refine ((((exp_moment hk hp).const_mul 2).sub (integrable_const c)).div_const a).mono_nonneg
    (by fun_prop) (.of_forall fun _ => sq_nonneg _) ?_
  refine .of_forall fun x => ?_
  change ‖x‖^2 ≤ (2*Real.exp (K x/2)-c)/a
  rw [le_div_iff₀ ha]
  linarith [lo x,Real.add_one_le_exp (K x/2)]

def law (K : Vec d → ℝ) (Z : ℝ) (x : Vec d) := Real.exp (-K x)/Z

lemma gibbs_entropy (hk : SmoothEnergy K) [IsProbabilityMeasure P] (hz : 0 < Z)
    (hp : P = volume.withDensity (fun x => ENNReal.ofReal (law K Z x))) :
    HasEntropy P ((∫ x, K x ∂P) + Real.log Z) := by
  have h₂ := gibbs_second hk (P := P) ⟨inferInstance,Z,hz,hp⟩
  have i := integrable_energy hk h₂
  have a := hk.1.continuous
  have g (x) : Real.log (law K Z x) = -K x - Real.log Z := by
    rw [law,Real.log_div (Real.exp_pos _).ne' hz.ne',Real.log_exp]
  refine ⟨inferInstance,h₂,law K Z,by unfold law; fun_prop,
    fun _ => div_nonneg (Real.exp_pos _).le hz.le,hp,?_,?_⟩
  · simp_rw [g]; exact i.neg.sub (integrable_const _)
  simp_rw [g]
  rw [integral_sub (show Integrable (fun x => -K x) P from i.neg) (integrable_const _),integral_neg]
  simp; ring

private lemma weighed {p f : Vec d → ℝ} (hm : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (he : Q = volume.withDensity (fun x => ENNReal.ofReal (p x))) (h : Integrable f Q) :
    Integrable (fun x => p x*f x) ∧ (∫ x, p x*f x) = ∫ x, f x ∂Q := by
  rw [he,integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  rw [he,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at h ⊢
  exact ⟨h,trivial⟩

theorem variational (hk : SmoothEnergy K) [IsProbabilityMeasure P] (hz : 0 < Z)
    (hp : P = volume.withDensity (fun x => ENNReal.ofReal (law K Z x)))
    (hq : HasEntropy Q H) : H ≤ (∫ x, K x ∂Q) + Real.log Z := by
  obtain ⟨pr,q,p,hm,hn,he,hi,rfl⟩ := hq
  have h := integrable_energy hk q
  have a := hk.1.continuous
  have b (x) : 0 < law K Z x := div_pos (Real.exp_pos _) hz
  obtain ⟨u,eu⟩ := weighed (p := law K Z) (by unfold law; fun_prop) (fun x => (b x).le) hp
    (integrable_const (1:ℝ))
  have g := (((integrable_const (1:ℝ)).sub h).sub (integrable_const (Real.log Z))).sub hi
  obtain ⟨v,ev⟩ := weighed hm hn he g
  have w := integral_mono v u (by
    intro x
    change p x*(1-K x-Real.log Z-Real.log (p x)) ≤ law K Z x*1
    rcases (hn x).eq_or_lt with h0|hx
    · rw [← h0,zero_mul,mul_one]; exact (b x).le
    have z := Real.log_le_sub_one_of_pos (div_pos (b x) hx)
    rw [Real.log_div (b x).ne' hx.ne',law,Real.log_div (Real.exp_pos _).ne' hz.ne',
      Real.log_exp] at z
    rw [mul_one,mul_comm,← le_div_iff₀ hx,law]
    linarith)
  rw [ev,eu] at w
  simp only [Pi.sub_apply] at w
  have s : Integrable (fun x => 1-K x) Q := (integrable_const _).sub h
  have t : Integrable (fun x => 1-K x-Real.log Z) Q := s.sub (integrable_const _)
  rw [integral_sub t hi,
    integral_sub s (integrable_const _),
    integral_sub (integrable_const _) h] at w
  simp at w
  linarith

def work (K : Vec d → ℝ) (z : Vec d × Vec d) := fderiv ℝ K z.1 (z.2-z.1)

lemma work_integrable (hk : SmoothEnergy K) [IsProbabilityMeasure P]
    (p : MemLp id 2 P) (q : MemLp id 2 Q) (hj : Coupled P Q J) : Integrable (work K) J := by
  have := prob_of_coupled hj
  obtain ⟨a,c,ha,lo⟩ := gaussian_minorant hk
  obtain ⟨b,_,hi⟩ := taylor_upper hk
  have g := (fst_mp hj).integrable_comp_of_integrable (integrable_energy hk p)
  have m := hk.1.continuous_fderiv (by norm_num)
  refine ((g.add ((cost_integrable p q hj).const_mul b)).sub
    (integrable_const c)).mono' (by unfold work; fun_prop) ?_
  refine .of_forall fun z => ?_
  have low (w) := (le_add_of_nonneg_left (mul_nonneg ha.le
    (sq_nonneg ‖z.1+w‖))).trans ((lo _).trans (hi z.1 w))
  have l := low (z.2-z.1)
  have r := low (-(z.2-z.1))
  rw [map_neg,norm_neg] at r
  change ‖work K z‖ ≤ K z.1+b*‖z.1-z.2‖^2-c
  rw [work,Real.norm_eq_abs,abs_le,norm_sub_rev]
  constructor <;> linarith

private lemma tangent_step (hk : SmoothEnergy K) [IsProbabilityMeasure P] (hz : 0 < Z)
    (hp : P = volume.withDensity (fun x => ENNReal.ofReal (law K Z x)))
    (hq : HasEntropy Q H) (hj : Coupled P Q J) {b t h : ℝ} (ht : 0 < t)
    (hi : HasEntropy (J.map (interpolate t)) h)
    (he : (1-t)*((∫ x, K x ∂P)+Real.log Z)+t*H ≤ h)
    (hu : ∀ x v, K (x+v) ≤ K x+fderiv ℝ K x v+b*‖v‖^2) :
    H - ((∫ x, K x ∂P)+Real.log Z) ≤ (∫ z, work K z ∂J)+b*t*cost J := by
  have p := gibbs_second hk (P := P) ⟨inferInstance,Z,hz,hp⟩
  have e := variational hk hz hp hi
  have k := hk.1.continuous.measurable
  have l : Measurable (interpolate t : Vec d × Vec d → Vec d) := by unfold interpolate; fun_prop
  have a := (fst_mp hj).integrable_comp_of_integrable (integrable_energy hk p)
  have c := (work_integrable hk p hq.2.1 hj).const_mul t
  have w := (cost_integrable p hq.2.1 hj).const_mul (b*t^2)
  have v := (integrable_map_measure k.aestronglyMeasurable l.aemeasurable).mp
    (have := hi.1; integrable_energy hk hi.2.1)
  have d := integral_mono v ((a.add c).add w) (by
    intro z
    have f := hu z.1 (t • (z.2-z.1))
    rw [map_smul,smul_eq_mul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_rev] at f
    change K (interpolate t z) ≤ K z.1+t*work K z+b*t^2*‖z.1-z.2‖^2
    rw [show interpolate t z = z.1+t • (z.2-z.1) by unfold interpolate; module,work]
    linarith)
  rw [integral_map l.aemeasurable k.aestronglyMeasurable] at e
  have i : Integrable (fun x => (K ∘ Prod.fst) x + t*work K x) J := a.add c
  simp only [Pi.add_apply] at d
  rw [integral_add i w,integral_add a c,integral_const_mul,integral_const_mul] at d
  have eq : (∫ z, K z.1 ∂J) = ∫ x, K x ∂P := by
    rw [← hj.1,integral_map measurable_fst.aemeasurable k.aestronglyMeasurable]
  simp only [Function.comp_def] at d
  rw [eq] at d
  apply le_of_mul_le_mul_left _ ht
  unfold cost sqCost at *
  linarith

theorem entropy_gradient (transport : MidpointTransport) (hk : SmoothEnergy K)
    [IsProbabilityMeasure P] (hz : 0 < Z)
    (hp : P = volume.withDensity (fun x => ENNReal.ofReal (law K Z x)))
    (hq : HasEntropy Q H) :
    ∃ J, Coupled P Q J ∧ (∀ R, Coupled P Q R → cost J ≤ cost R) ∧
      H - ((∫ x, K x ∂P)+Real.log Z) ≤ ∫ z, work K z ∂J := by
  obtain ⟨b,_,hu⟩ := taylor_upper hk
  obtain ⟨J,hj,opt,_,path⟩ := transport _ P Q _ H (gibbs_entropy hk hz hp) hq 0 (by simp)
  refine ⟨J,hj,opt,?_⟩
  have a : Tendsto (fun t : ℝ => (∫ z, work K z ∂J)+b*t*cost J) (𝓝[>] 0)
      (𝓝 (∫ z, work K z ∂J)) := by
    have c : Continuous (fun t : ℝ => (∫ z, work K z ∂J)+b*t*cost J) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply ge_of_tendsto a
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t ht ht'
  obtain ⟨h,hi,he⟩ := path t ⟨le_of_lt ht,le_of_lt ht'⟩
  exact tangent_step hk hz hp hq hj ht hi he hu

end Orient.Vib
