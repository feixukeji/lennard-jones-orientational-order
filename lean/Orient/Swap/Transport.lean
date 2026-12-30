import Orient.Couple

/-! §7.2. Variational inequality on a support and quadratic transport
after whitening. No extension of the energy across hard walls is required. -/
noncomputable section
open Set MeasureTheory Filter Orient.Couple
namespace Orient.Swap

variable {d : ℕ} {P Q : Measure (Vec d)} {H H' c Z : ℝ}
  {s : Set (Vec d)} {K q : Vec d → ℝ}

lemma variational (hp : HasEntropy P H) (hs : ∀ᵐ x ∂P, x ∈ s)
    (hi : Integrable K P) (hq : ∀ x, 0 ≤ q x) (hn : (∫ x, q x) = 1)
    (h : ∀ x ∈ s, q x = Real.exp (-K x-Z)) :
    H - (∫ x, K x ∂P) ≤ Z := by
  obtain ⟨pr,_,p,pm,pn,pe,pi,e⟩ := hp
  let f := fun x => (1-Z) - K x - Real.log (p x)
  have fi : Integrable f P := ((integrable_const _).sub hi).sub pi
  rw [pe,ae_withDensity_iff pm.ennreal_ofReal] at hs
  have bound : ∀ᵐ x, p x * f x ≤ q x := by
    filter_upwards [hs] with x mem
    by_cases pos : 0 < p x
    · have t := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-K x-Z)) pos)
      rw [Real.log_div (Real.exp_pos _).ne' pos.ne',Real.log_exp] at t
      rw [h x (mem (ENNReal.ofReal_pos.mpr pos).ne'),mul_comm,← le_div_iff₀ pos]
      unfold f
      linarith
    rw [le_antisymm (not_lt.mp pos) (pn x),zero_mul]
    exact hq _
  have gi : Integrable q := Integrable.of_integral_ne_zero (by rw [hn]; norm_num)
  have pf : Integrable (fun x => p x * f x) := by
    rw [pe,integrable_withDensity_iff_integrable_smul' pm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at fi
    simpa only [ENNReal.toReal_ofReal (pn _),smul_eq_mul] using fi
  have le : (∫ x, f x ∂P) ≤ 1 := by
    rw [pe,integral_withDensity_eq_integral_toReal_smul pm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (pn _),smul_eq_mul]
    exact (integral_mono_ae pf gi bound).trans_eq hn
  unfold f at le
  have di : Integrable (fun x => (1-Z) - K x) P := (integrable_const _).sub hi
  rw [integral_sub di pi,integral_sub (integrable_const (1-Z)) hi,
    integral_const,probReal_univ,one_smul] at le
  linarith

lemma midpoint_gap {loss : ℝ} (transport : MidpointTransport)
    (hp : HasEntropy P H) (hq : HasEntropy Q H')
    (sm : MeasurableSet s) (ps : ∀ᵐ x ∂P, x ∈ s) (qs : ∀ᵐ x ∂Q, x ∈ s)
    (km : Measurable K) (kp : Integrable K P) (kq : Integrable K Q)
    (low : ∃ b, ∀ x ∈ s, b ≤ K x)
    (conv : ∀ x ∈ s, ∀ y ∈ s, let m := interpolate (1/2) (x,y)
      m ∈ s ∧ K m ≤ (K x+K y)/2 - c/8*‖x-y‖^2)
    (opt : Z - loss ≤ H' - (∫ x, K x ∂Q))
    (gibbs : ∀ (R : Measure (Vec d)) F, HasEntropy R F → (∀ᵐ x ∂R, x ∈ s) →
      Integrable K R → F - (∫ x, K x ∂R) ≤ Z) :
    ∃ J, Coupled P Q J ∧ (∀ J', Coupled P Q J' → cost J ≤ cost J') ∧
      c*cost J ≤ 4*(Z - H + (∫ x, K x ∂P) + loss) := by
  obtain ⟨J,hj,ho,_,ent⟩ := transport d P Q H H' hp hq 0 (by simp)
  let m := @interpolate d (1/2)
  have hm : Measurable m := by unfold m interpolate; fun_prop
  obtain ⟨F,hf,le⟩ := ent (1/2) (by constructor <;> norm_num)
  have := hp.1
  have := prob_of_coupled hj
  have both : ∀ᵐ z ∂J, z.1 ∈ s ∧ z.2 ∈ s :=
    ((fst_mp hj).quasiMeasurePreserving.ae ps).and ((snd_mp hj).quasiMeasurePreserving.ae qs)
  let bound := fun z : Vec d × Vec d => (K z.1+K z.2)/2 - c/8*sqCost z
  have hi := (fst_mp hj).integrable_comp_of_integrable kp
  have hi' := (snd_mp hj).integrable_comp_of_integrable kq
  have hc := cost_integrable hp.2.1 hq.2.1 hj
  have bi : Integrable bound J :=
    ((hi.add hi').div_const _).sub (hc.const_mul _)
  have small : (K ∘ m) ≤ᵐ[J] bound := both.mono fun z h => (conv _ h.1 _ h.2).2
  obtain ⟨b,hb⟩ := low
  have mi : Integrable (K ∘ m) J := by
    refine ((integrable_const |b|).add bi.abs).mono' (km.comp hm).aestronglyMeasurable ?_
    filter_upwards [both,small] with z h le
    change ‖K (m z)‖ ≤ |b| + |bound z|
    change K (m z) ≤ bound z at le
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs b,hb _ (conv _ h.1 _ h.2).1,abs_nonneg (bound z)],
      by linarith [le_abs_self (bound z),abs_nonneg b]⟩
  have ms : ∀ᵐ x ∂J.map m, x ∈ s :=
    (ae_map_iff hm.aemeasurable sm).mpr
      (both.mono fun z h => (conv _ h.1 _ h.2).1)
  have G := gibbs (J.map m) F hf ms
    ((integrable_map_measure km.aestronglyMeasurable hm.aemeasurable).mpr mi)
  rw [integral_map hm.aemeasurable km.aestronglyMeasurable] at G
  have t := integral_mono_ae mi bi small
  change (∫ z, K (m z) ∂J) ≤ ∫ z, ((K ∘ Prod.fst) z + (K ∘ Prod.snd) z)/2 -
    c/8*sqCost z ∂J at t
  have su : Integrable (fun z => ((K ∘ Prod.fst) z + (K ∘ Prod.snd) z)/2) J :=
    (hi.add hi').div_const _
  have co : Integrable (fun z => c/8*sqCost z) J := hc.const_mul _
  rw [integral_sub su co,integral_div,
    integral_add hi hi',integral_const_mul] at t
  have p := integral_map (μ := J) measurable_fst.aemeasurable km.aestronglyMeasurable
  have u := integral_map (μ := J) measurable_snd.aemeasurable km.aestronglyMeasurable
  rw [hj.1] at p
  rw [hj.2] at u
  simp only [Function.comp_apply] at t
  rw [← p,← u] at t
  refine ⟨J,hj,ho,?_⟩
  change c * (∫ z, sqCost z ∂J) ≤ _
  linarith

lemma midpoint_cost (transport : MidpointTransport)
    (hp : HasEntropy P H) (hq : HasEntropy Q H')
    (sm : MeasurableSet s) (ps : ∀ᵐ x ∂P, x ∈ s) (qs : ∀ᵐ x ∂Q, x ∈ s)
    (km : Measurable K) (kp : Integrable K P) (kq : Integrable K Q)
    (low : ∃ b, ∀ x ∈ s, b ≤ K x)
    (conv : ∀ x ∈ s, ∀ y ∈ s, let m := interpolate (1/2) (x,y)
      m ∈ s ∧ K m ≤ (K x+K y)/2 - c/8*‖x-y‖^2)
    (opt : H' - (∫ x, K x ∂Q) = Z)
    (gibbs : ∀ (R : Measure (Vec d)) F, HasEntropy R F → (∀ᵐ x ∂R, x ∈ s) →
      Integrable K R → F - (∫ x, K x ∂R) ≤ Z) :
    ∃ J, Coupled P Q J ∧ (∀ J', Coupled P Q J' → cost J ≤ cost J') ∧
      c*cost J ≤ 4*(Z - H + ∫ x, K x ∂P) := by
  simpa only [add_zero] using midpoint_gap (loss := 0) transport hp hq sm ps qs km kp kq low
    conv (by rw [sub_zero,opt]) gibbs

/-- Quadratic cost against a normalized reference, including densities
which vanish off the feasible set. -/
theorem transport_cost (transport : MidpointTransport)
    (hp : HasEntropy P H) (ps : ∀ᵐ x ∂P, x ∈ s)
    (sm : MeasurableSet s) (km : Measurable K) (kp : Integrable K P)
    (low : ∃ b, ∀ x ∈ s, b ≤ K x)
    (conv : ∀ x ∈ s, ∀ y ∈ s, let m := interpolate (1/2) (x,y)
      m ∈ s ∧ K m ≤ (K x+K y)/2 - c/8*‖x-y‖^2)
    (pr : IsProbabilityMeasure Q) (qm : MemLp id 2 Q) (kq : Integrable K Q)
    (den : Density Q q) (norm : (∫ x, q x) = 1)
    (pos : ∀ x, 0 < q x → x ∈ s) (eq : ∀ x ∈ s, q x = Real.exp (-K x-Z)) :
    ∃ J, Coupled P Q J ∧ (∀ J', Coupled P Q J' → cost J ≤ cost J') ∧
      c*cost J ≤ 4*(Z - H + ∫ x, K x ∂P) := by
  have qs : ∀ᵐ x ∂Q, x ∈ s := den.pos.mono pos
  have lg : (fun x => Real.log (q x)) =ᵐ[Q] fun x => -K x-Z :=
    qs.mono fun x hx => by simp only [eq x hx,Real.log_exp]
  have hq : HasEntropy Q ((∫ x, K x ∂Q) + Z) := by
    refine ⟨pr,qm,q,den.meas,den.nn,den.eq,(kq.neg.sub (integrable_const Z)).congr lg.symm,?_⟩
    have neg : Integrable (fun x => -K x) Q := kq.neg
    rw [integral_congr_ae lg,integral_sub neg (integrable_const Z),integral_neg,
      integral_const,probReal_univ,one_smul]
    ring
  exact midpoint_cost transport hp hq sm ps qs km kp kq low conv (by ring)
    fun _ _ ent support int => variational ent support int den.nn norm eq

end Orient.Swap
