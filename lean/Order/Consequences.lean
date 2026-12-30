import Order.Kernel
import Order.Smoothed
import Order.Marks
import Orient.Tail

open MeasureTheory ProbabilityTheory Filter Topology LJ LJ.Local
open scoped ComplexConjugate
noncomputable section
namespace Orient

variable {m n β μ ℓ q C c : ℝ} {P : Measure Config}

theorem no_position [StandardBorelSpace Config]
    (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P) :
    NoPosition P := by
  have := hP.prob
  exact ⟨⟨condExpKernel P tail, inferInstance,
      fun _ h => condExp_ae_eq_integral_condExpKernel tail_le h,
      tail_law_stationary hn hm hb hP⟩,
    fun _ _ h hc k kc => smoothed_limit hn hm hb hP h hc k kc⟩

theorem limits (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : Exp.IsGibbs m n β μ P) (ℓ q : ℝ) :
    let H := ∫ S, ‖P[h ℓ q 0 | tail] S‖^2 ∂P
    let D := ∫ S, (P[N 0 | tail] S)^2 ∂P
    Tendsto (fun y => ∫ S, conj (h ℓ q 0 S) * h ℓ q y S ∂P) far (𝓝 (H : ℂ)) ∧
    Tendsto (fun y => ∫ S, N 0 S * N y S ∂P) far (𝓝 D) ∧
    0 ≤ H ∧ H ≤ D := by
  have := hP.prob
  have g := h_lp hn hm hb hP ℓ q
  have d := N_lp hn hm hb hP
  refine ⟨?_,?_,integral_nonneg (fun _ => sq_nonneg _),?_⟩
  · simpa only [h,tr_tr,RCLike.ofReal_eq_complex_ofReal] using
      corr_limit hn hm hb hP g (h_meas _ _) (h_local _ _)
  · simpa only [N,tr_tr,pow_two] using
      mixed_limit hn hm hb hP d d N_meas N_local
  · exact integral_mono_ae (g.condExp one_le_two).norm.integrable_sq
      (d.condExp one_le_two).integrable_sq
      ((mark_tail hn hm hb hP ℓ q).mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem extend_marks (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : Exp.IsGibbs m n β μ P) (hc : 0 < c) (hord : Order ℓ q β C c P) :
    Other ℓ q β (2*C) c P := by
  have : far.NeBot := by rw [far,comap_norm_atTop]; infer_instance
  obtain ⟨⟨H,D,hH,hD,lo,hlo,_⟩,hd,hmean,_⟩ := hord
  obtain ⟨a,b,_⟩ := limits hn hm hb hP ℓ q
  have eH := Complex.ofReal_injective (tendsto_nhds_unique a hH)
  have eD := tendsto_nhds_unique b hD
  have pos := hc.trans_le lo
  intro f hf
  obtain ⟨H',h',up,err,one⟩ := other_marks hn hm hb hP hf
  rw [eD] at up
  rw [eH,eD] at err
  refine ⟨H',D,h',hD,lo,?_,(div_le_one pos).mpr up,?_⟩
  · rw [le_div_iff₀ pos, mul_div_assoc]
    rw [le_div_iff₀ pos] at hlo
    linarith
  · rw [le_div_iff₀ hd,mul_div_assoc]
    rw [le_div_iff₀ hd] at hmean
    linarith

theorem full_iff [StandardBorelSpace Config] : Full ↔ Main := by
  constructor
  · intro h m n hn hm l u he hu
    obtain ⟨q₀,h₀,a⟩ := h m n hn hm l u he hu
    refine ⟨q₀,h₀,fun q hq hq' => ?_⟩
    obtain ⟨C,c,B,hC,hc,hB,b⟩ := a q hq hq'
    refine ⟨C,c,B,hC,hc,hB,fun β hβ μ hμ => ?_⟩
    obtain ⟨t,ht,e,P,hP,st,o,_⟩ := b β hβ μ hμ
    exact ⟨t,ht,e,P,hP,st,o⟩
  · intro h m n hn hm l u he hu
    obtain ⟨q₀,h₀,a⟩ := h m n hn hm l u he hu
    refine ⟨q₀,h₀,fun q hq hq' => ?_⟩
    obtain ⟨C,c,B,hC,hc,hB,b⟩ := a q hq hq'
    refine ⟨2*C,c,B,by positivity,hc,hB,fun β hβ μ hμ => ?_⟩
    obtain ⟨t,ht,e,P,hP,st,o⟩ := b β hβ μ hμ
    have hn' : 2 < n := by linarith
    have hb := hB.trans_le hβ
    refine ⟨t,ht,e,P,hP,st,?_,no_position hn' hm hb hP,extend_marks hn' hm hb hP hc o⟩
    have small : 1 - 2*C/β ≤ 1-C/β :=
      sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hb.le) _
    obtain ⟨⟨H,D,hH,hD,lo,hlo,hi⟩,hd,hmean,broken⟩ := o
    exact ⟨⟨H,D,hH,hD,lo,small.trans hlo,hi⟩,hd,small.trans hmean,broken⟩

end Orient
