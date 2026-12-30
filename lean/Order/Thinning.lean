import Order.VolumePoint
import Order.DiscIntegrals
import Order.DiscSeries
import Order.KernelCost

/-! Lemma 2.1. Integrating the image comparison costs at most one
area factor. The two extra inverse powers of the period come from the
power-six decay of the interaction. -/
noncomputable section
open MeasureTheory Filter LJ Finset
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

variable {w : Window} {k n : ℕ} {p : Period} {x : Args k} {z : Plane}
  {R C J T η β : ℝ}

def discLaw (z : Plane) (R : ℝ) (n : ℕ) :=
  Measure.pi (fun _ : Fin (n+1) => volume.restrict (Metric.ball z R))

def volumeCost (J β : ℝ) (n : ℕ) :=
  (J * Real.exp (-2*β))^n * (n:ℝ)^n * (n:ℝ)^4 * (leafCost 1)^n

private lemma volumeCost_nn (hJ : 0 < J) (β : ℝ) (n : ℕ) : 0 ≤ volumeCost J β n := by
  have := leafCost_pos 1
  unfold volumeCost
  positivity

private theorem stepCost_integral (n : ℕ) (hC : 0 < C) (hJ : 0 < J)
    (hb : 0 < β) (hp : 4 < p.L) (hr : 4*R < p.L) (hT : 0 < T) (hk : (k:ℝ) ≤ T*p.L^2)
    (z v : Plane) :
    let f := stepCost p C J β (0 : Fin (n+1)) v k
    Measurable f ∧ (∫⁻ y, ENNReal.ofReal (f y) ∂discLaw z R n) ≤
      ENNReal.ofReal (volumeCost J β (n+1) * (C*(2*cost+T+2)*β/p.L^4)) := by
  intro f
  obtain ⟨hm,h⟩ := volume_integral hp hT hk (0 : Fin (n+1)) v
  have hg := restricted_kernel (z := z) hr v hm h
  have m : Measurable (fun y : Args (n+1) => p.fold ∘ y) :=
    measurable_pi_iff.mpr fun i => p.measurable_fold.comp (measurable_pi_apply i)
  let s := ((n+1 : ℕ):ℝ) * (J*Real.exp (-2*β))^(n+1) * (C*β/p.L^6)
  have hs : 0 ≤ s := by unfold s; positivity
  refine ⟨measurable_const.mul (hm.comp m),?_⟩
  simp only [f,stepCost,Fintype.card_fin] at hg ⊢
  change (∫⁻ y, ENNReal.ofReal (s * volumeKernel p k (0 : Fin (n+1)) v (p.fold ∘ y))
    ∂discLaw z R n) ≤ _
  simp_rw [ENNReal.ofReal_mul hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hg (ENNReal.ofReal s)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hs]
  congr 1
  unfold volumeCost s
  have hL := p.pos
  field_simp

private theorem difference_integral {α : Type} [MeasurableSpace α] {ν : Measure α}
    {f g F G : α → ℝ} {a b : ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hm : Measurable F)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : (∫⁻ y, ENNReal.ofReal (F y) ∂ν) ≤ ENNReal.ofReal a)
    (hG : (∫⁻ y, ENNReal.ofReal (G y) ∂ν) ≤ ENNReal.ofReal b)
    (h : ∀ᵐ y ∂ν, |f y - g y| ≤ F y + G y) :
    |(∫ y, f y ∂ν) - ∫ y, g y ∂ν| ≤ a + b := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ y, ‖(f-g) y‖ ∂ν) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    (hf.sub hg).norm.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg ha hb)
  have le := lintegral_mono_ae (h.mono fun y hy =>
    (ENNReal.ofReal_le_ofReal hy).trans ENNReal.ofReal_add_le)
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  rw [lintegral_add_left hm.ennreal_ofReal] at le
  rw [ENNReal.ofReal_add ha hb]
  exact le.trans (add_le_add hF hG)

theorem disc_terms (hs : Suitable w η) (hC : 0 < C) (hJ : 0 < J)
    (h : RankEstimate w η C J) :
    ∃ D, 0 < D ∧ DiscTerms w η J D := by
  let T := ((η/2)^2)⁻¹
  have ht := hs.1
  have hT : 0 < T := by unfold T; positivity
  let E := C*(2*cost+T+2)
  have hE : 0 < E := by have := cost_pos; unfold E; positivity
  refine ⟨2*E,by positivity,?_⟩
  intro β μ hb hm p q hp hq z R hr k x u hx rp rq j n
  have bp : 0 < β := by linarith
  have hp' : 4 < p.L := by linarith
  have hq' := hp'.trans_le hq
  have hs' := hr.trans_le hq
  have hk : (k:ℝ) ≤ T*p.L^2 := disc_size ht (by linarith [hs.2.1]) hp' hr
    (step_locations hx rp).1 (rp.2 x (by simpa using radius_nonneg [u]))
  have hk' : (k:ℝ) ≤ T*q.L^2 := hk.trans (by have := p.pos; gcongr)
  obtain ⟨m₁,c₁⟩ := stepCost_integral j hC hJ bp hp' hr hT hk z (x u.1.1)
  obtain ⟨_,c₂⟩ := stepCost_integral j hC hJ bp hq' hs' hT hk' z (x u.1.1)
  obtain ⟨ae,i₁,e₁⟩ := step_integral hs hp' (by linarith : 1 ≤ β) hm rp hx hr univ j
  obtain ⟨_,i₂,e₂⟩ := step_integral hs hq' (by linarith : 1 ≤ β) hm rq hx hs' univ j
  have v := volumeCost_nn hJ β (j+1)
  have g := difference_integral i₁ i₂ m₁
    (mul_nonneg v (by change 0 ≤ E*β/p.L^4; positivity))
    (mul_nonneg v (by change 0 ≤ E*β/q.L^4; positivity)) c₁ c₂
    (ae.mono fun _ hy => point_gap h ht hp' hq' hb hm hr hs' hx rp rq hy.2 hy.1 univ)
  rw [e₁,e₂,← sub_div,abs_div,Nat.abs_cast]
  refine div_le_div_of_nonneg_right (g.trans ?_) (by positivity)
  change volumeCost J β n * (E*β/p.L^4) + volumeCost J β n * (E*β/q.L^4) ≤
    volumeCost J β n * (2*E*β/p.L^4)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v
  have e : E*β/q.L^4 ≤ E*β/p.L^4 := by have := p.pos; gcongr
  exact (add_le_add_right e (E*β/p.L^4)).trans_eq (by ring)

end Orient.Thin.Cluster

namespace Orient
open Thin Thin.Cluster

/-- The initial correction, for every exponent pair and chemical potential
window. All constants are independent of the torus and chemical potential. -/
theorem lemma21 : InitialBounds := by
  apply close_volume
  intro w
  obtain ⟨η₁,h₁,hs⟩ := suitable_exists w
  obtain ⟨η₂,h₂,hr⟩ := rank_estimate w
  refine ⟨min η₁ η₂,lt_min h₁ h₂,fun η he ha => ?_⟩
  obtain ⟨a,b⟩ := le_min_iff.mp ha
  obtain ⟨C,J,hC,hJ,h⟩ := hr η he b
  obtain ⟨D,hD,h'⟩ := disc_terms (hs η he a) hC hJ h
  exact sum_disc_terms (hs η he a) hJ hD h'

theorem thinning : Thinning := by
  intro w
  obtain ⟨η₀,h₀,t⟩ := lemma21 w
  refine ⟨η₀,h₀,fun η he ha => ?_⟩
  obtain ⟨C,β₀,hC,hβ,h⟩ := t η he ha
  refine ⟨32,C,1,β₀,by norm_num,zero_lt_one.trans_le hC,one_pos,hβ,fun β hb μ hμ => ?_⟩
  obtain ⟨reg,vol,ops,bits,cpl⟩ := h β hb μ hμ
  refine ⟨canonical w β μ η,?_⟩
  unfold ThinAt
  rw [neg_one_mul]
  refine ⟨⟨reg,vol,?_⟩,bits,?_⟩
  · intro j hj hj' p hp
    apply ops j hj hj' p
    cases p with
    | none => rfl
    | some => exact hp
  intro p hp
  obtain ⟨J,hf,hs,ha,_,hm⟩ := cpl p hp
  refine ⟨J,hf,hs,ha,hm.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)⟩
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by unfold Period.area; positivity) hC) (Real.exp_pos _).le

end Orient
