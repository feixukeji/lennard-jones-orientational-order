import Orient.Swap.Str.Moment

/-! Concentration by transport, valid also for hard walls. In the
whitened coordinates it suffices to check the dual norm of the test. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Orient.Couple
namespace Orient.Swap.Str.Gibbs

variable {d : ℕ} (G : Gibbs d) {c v : ℝ}

lemma free : HasEntropy G.P ((∫ x, G.K x ∂G.P)+G.Z) := by
  simpa using G.cond_entropy MeasurableSet.univ (by simp)

theorem signed_tail (mt : MidpointTransport) (hc : 0 < c) (h : G.Strong c)
    {f : Vec d → ℝ} (m : Measurable f) (i : Integrable f G.P) (center : ∫ x, f x ∂G.P = 0)
    (hv : 0 < v) (lip : ∀ x y, (f x-f y)^2 ≤ v*‖x-y‖^2)
    {u : ℝ} (hu : 0 ≤ u) :
    G.P.real {x | u ≤ f x} ≤ Real.exp (-c*u^2/v) := by
  let A := {x | u ≤ f x}
  have a : MeasurableSet A := measurableSet_le measurable_const m
  by_cases hz : G.P A = 0
  · exact (show G.P.real A = 0 by simp [measureReal_def,hz]).le.trans (Real.exp_pos _).le
  have p := G.cond_entropy a hz
  obtain ⟨int,feas⟩ := G.cond_ok hz
  obtain ⟨J,hj,_,b⟩ := midpoint_cost (Z := G.Z) mt p G.free G.sm feas G.feasible G.km
    int G.ki G.low h (by ring)
    (fun _ _ ent s k => variational ent s k G.den.nn G.norm G.eq)
  have := p.1
  have := prob_of_coupled hj
  have l := fst_mp hj
  have r := snd_mp hj
  have k := r.integrable_comp_of_integrable i
  have ci := cost_integrable p.2.1 G.lp hj
  have e : (∫ z, (f ∘ Prod.snd) z ∂J) = 0 := (Fibre.pull r m).trans center
  have le : u^2 ≤ v * cost J := by
    have bound : ∀ᵐ z ∂J, u^2-2*u*(f ∘ Prod.snd) z ≤ v*sqCost z := by
      filter_upwards [l.quasiMeasurePreserving.ae (G.restricted a)] with z h'
      change u ≤ f z.1 at h'
      change u^2-2*u*f z.2 ≤ v*‖z.1-z.2‖^2
      linarith only [lip z.1 z.2,sq_nonneg (f z.1-f z.2-u),mul_le_mul_of_nonneg_left h' hu]
    have t := integral_mono_ae ((integrable_const (u^2)).sub (k.const_mul (2*u)))
      (ci.const_mul v) bound
    erw [integral_sub (integrable_const _) (k.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul,e,mul_zero,sub_zero,integral_const_mul] at t
    exact t
  have pos : 0 < G.P.real A := ENNReal.toReal_pos hz (measure_ne_top _ _)
  rw [← Real.log_le_iff_le_exp pos,le_div_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_right b hv.le,mul_le_mul_of_nonneg_left le hc.le]

theorem square_tail (mt : MidpointTransport) (hc : 0 < c) (h : G.Strong c)
    {f : Vec d → ℝ} (m : Measurable f) (i : Integrable f G.P) (center : ∫ x, f x ∂G.P = 0)
    (hv : 0 < v) (lip : ∀ x y, (f x-f y)^2 ≤ v*‖x-y‖^2)
    {u : ℝ} (hu : 0 ≤ u) :
    G.P.real {x | u ≤ f x^2} ≤ 2*Real.exp (-c*u/v) := by
  have a := G.signed_tail mt hc h m i center hv lip (Real.sqrt_nonneg u)
  have b := G.signed_tail mt hc h (f := fun x => -f x) m.neg i.neg
    (by rw [integral_neg,center,neg_zero]) hv
    (fun x y => by rw [show -f x - -f y = -(f x-f y) by ring,neg_sq]; exact lip x y)
    (Real.sqrt_nonneg u)
  rw [Real.sq_sqrt hu] at a b
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add a b))
  intro x hx
  change u ≤ f x^2 at hx
  simpa only [Set.mem_union,Set.mem_ofPred_eq,← le_abs] using
    (Real.sqrt_le_iff.mpr ⟨abs_nonneg (f x),by rwa [sq_abs]⟩ : Real.sqrt u ≤ |f x|)

theorem variance (mt : MidpointTransport) (hc : 0 < c) (h : G.Strong c)
    {f : Vec d → ℝ} (m : Measurable f) (i : Integrable f G.P) (center : ∫ x, f x ∂G.P = 0)
    (hv : 0 < v) (lip : ∀ x y, (f x-f y)^2 ≤ v*‖x-y‖^2) :
    Integrable (fun x => f x^2) G.P ∧
      (∫ x, f x^2 ∂G.P) ≤ v/c*2*series 1 := by
  let g := fun x => c*f x^2/v
  apply bins (A := univ) MeasurableSet.univ (m.pow_const 2)
    (show Measurable g by unfold g; fun_prop) (fun x => sq_nonneg _)
    (by positivity) (by norm_num)
  · intro n
    have t := G.square_tail mt hc h m i center hv lip
      (show 0 ≤ (n:ℝ)*v/c by positivity)
    rw [show -c*((n:ℝ)*v/c)/v = -n by field_simp] at t
    refine le_trans (measureReal_mono ?_) t
    intro x hx
    have a : (n:ℝ) ≤ c*f x^2/v := hx.2
    rw [le_div_iff₀ hv] at a
    exact (div_le_iff₀' hc).mpr a
  refine .of_forall fun x => Or.inr ⟨mem_univ _,by unfold g; positivity,?_⟩
  rw [pow_one,mul_add,mul_one,show v/c*g x = f x^2 by unfold g; field_simp]
  exact le_add_of_nonneg_left (by positivity)

end Orient.Swap.Str.Gibbs
