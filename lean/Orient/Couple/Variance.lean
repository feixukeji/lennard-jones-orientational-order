import Orient.Couple.Box
import Orient.Couple.Perturb
import Mathlib.Probability.Moments.Variance

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {K f D : Vec d → ℝ} {P : Measure (Vec d)}

lemma setIntegral_boltzmann {Z : ℝ} (hZ : 0 < Z) (hk : Continuous K)
    (hp : P = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-K x) / Z)))
    {S : Set (Vec d)} (hS : MeasurableSet S) (f : Vec d → ℝ) :
    (∫ x in S, f x ∂P) = ∫ x in S, (Real.exp (-K x) / Z) * f x := by
  rw [hp, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hS]
  simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]

private lemma tilt_integral [IsProbabilityMeasure P] {S : Set (Vec d)}
    (hS : IsCompact S) (hf : Continuous f) (hc : Continuous D) (t : ℝ)
    (ht : ∀ x ∈ S, 1/2 ≤ tilt f D t x) :
    (∫ x in S, max (1/2) (tilt f D t x) ∂P) =
      P.real S + t * (∫ x in S, f x ∂P) + t^2 * (∫ x in S, D x ∂P) := by
  have hfi := (hf.continuousOn.integrableOn_compact hS (μ := P)).const_mul t
  have hdi := (hc.continuousOn.integrableOn_compact hS (μ := P)).const_mul (t^2)
  rw [setIntegral_congr_fun hS.measurableSet (g := tilt f D t) (fun x hx => max_eq_right (ht x hx))]
  unfold tilt
  rw [integral_add (f := fun x => 1 + t * f x) ((integrable_const (1:ℝ)).add hfi) hdi,
    integral_add (integrable_const _) hfi,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]

private lemma weighted_product {Z : ℝ} (hZ : 0 < Z) {x y : Vec d} {r s : ℝ}
    (h : r * s ≤ Real.exp (gap K x y)) :
    (Real.exp (-K x) / Z * r) * (Real.exp (-K y) / Z * s) ≤
      (Real.exp (-K ((2:ℝ)⁻¹ • (x+y))) / Z)^2 := by
  calc
    _ = (Real.exp (-K x) / Z * (Real.exp (-K y) / Z)) * (r*s) := by ring
    _ ≤ _ * Real.exp (gap K x y) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [div_mul_div_comm, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add,
        div_pow, ← Real.exp_nat_mul]
      unfold gap
      rw [← sq Z]
      congr 2
      ring

private theorem second_variation {r : ℝ} (hr : 0 < r)
    (hk : SmoothEnergy K) (hp : Boltzmann K P) (hf : ContDiff ℝ 1 f)
    (hc : Continuous D) {G : Vec d × Vec d → ℝ} (hG : Continuous G)
    (hd : ∀ x y v, (fderiv ℝ f x v)^2 ≤ G (x,y) * Hess K y v)
    (hslack : ∀ x, 2 * D x + max 0 (G (x,x)) < f x ^ 2) :
    2 * P.real (box d r) * (∫ x in box d r, D x ∂P) ≤ (∫ x in box d r, f x ∂P)^2 := by
  obtain ⟨hP, Z, hZ, hp⟩ := hp
  have hb := compact_box d r
  have h₁ := tilt_pos hf.continuous hc hb
  have h₂ := tilt_product hk hf hc hG hd hslack hb
  have h₃ : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ))
  obtain ⟨t,⟨⟨ht, hnt⟩, ht₂⟩, ht₀⟩ := (((h₁.and (h₃.eventually h₁)).and
    h₂).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  let W := fun x => Real.exp (-K x) / Z
  let F := fun s x => max (1/2) (tilt f D s x)
  have hw : Continuous W := by have := hk.1.continuous; unfold W; fun_prop
  have hF (s : ℝ) : Continuous fun x => W x * F s x := by
    have := hf.continuous
    unfold F tilt
    fun_prop
  have hpos (s : ℝ) (x : Vec d) : 0 < W x * F s x :=
    mul_pos (div_pos (Real.exp_pos _) hZ) (lt_max_of_lt_left (by norm_num))
  have hi : (∫ x in box d r, F t x ∂P) * (∫ x in box d r, F (-t) x ∂P) ≤
      (∫ _ in box d r, (1:ℝ) ∂P)^2 := by
    simp only [setIntegral_boltzmann hZ hk.1.continuous hp hb.measurableSet, mul_one]
    refine prekopa_box hr (hF t) (hF (-t)) hw (hpos t) (hpos (-t)) ?_
    intro x hx y hy
    apply weighted_product hZ
    unfold F
    rw [max_eq_right (ht x hx), max_eq_right (hnt y hy)]
    exact ht₂ (x,y) ⟨hx,hy⟩
  unfold F at hi
  rw [tilt_integral hb hf.continuous hc t ht, tilt_integral hb hf.continuous hc (-t) hnt,
    setIntegral_const, smul_eq_mul, mul_one] at hi
  have ht' : 0 < t := ht₀
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht')
  nlinarith only [hi, sq_nonneg (t^2 * ∫ x in box d r, D x ∂P)]

lemma tendsto_box {f : Vec d → ℝ} (hi : Integrable f P) :
    Tendsto (fun r => ∫ x in box d r, f x ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
  have hm : Monotone (box d) := by
    intro s t h x hx
    exact ⟨fun i => (neg_le_neg h).trans (hx.1 i), fun i => (hx.2 i).trans h⟩
  have hu : (⋃ r : ℝ, box d r) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx (i : Fin d) : -‖WithLp.ofLp x‖ ≤ x i ∧ x i ≤ ‖WithLp.ofLp x‖ :=
      abs_le.mp (norm_le_pi_norm (WithLp.ofLp x) i)
    exact mem_iUnion.mpr ⟨‖WithLp.ofLp x‖, fun i => (hx i).1, fun i => (hx i).2⟩
  simpa only [hu, setIntegral_univ] using tendsto_setIntegral_of_monotone
    (fun r => (compact_box d r).measurableSet) hm hi.integrableOn

theorem variance_bound (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (hf : ContDiff ℝ 1 f) (hi : MemLp f 2 P)
    {g : Vec d → ℝ} (hg : Integrable g P)
    (hd : ∀ x v, (fderiv ℝ f x v)^2 ≤ g x * Hess K x v) (pg : ∀ x, 0 ≤ g x) :
    (∫ x, (f x - ∫ y, f y ∂P)^2 ∂P) ≤ ∫ x, g x ∂P := by
  have := hp.1
  rw [← variance_eq_integral hi.aemeasurable, variance_eq_sub hi]
  obtain ⟨G, hG, hle, hd'⟩ := dual_form hk hf hd pg
  let U := fun x => max 0 (G (x,x))
  have hu : Continuous U := by unfold U; fun_prop
  have hul (x) : U x ≤ g x := max_le (pg x) (hle x)
  have hui : Integrable U P := hg.mono_nonneg hu.aestronglyMeasurable
    (Eventually.of_forall fun _ => le_max_left _ _) (Eventually.of_forall hul)
  apply le_trans _ (integral_mono hui hg hul)
  by_contra! h
  let ε := ((∫ x, f x ^ 2 ∂P) - (∫ x, f x ∂P)^2 - ∫ x, U x ∂P) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  let D := fun x => (f x ^ 2 - U x - ε) / 2
  have hc : Continuous D := by have := hf.continuous; unfold D; fun_prop
  have hdi : Integrable D P := ((hi.integrable_sq.sub hui).sub (integrable_const ε)).div_const 2
  have hslack (x) : 2 * D x + max 0 (G (x,x)) < f x ^ 2 := by unfold D U; linarith
  have hl : Tendsto (fun r => P.real (box d r)) atTop (𝓝 1) := by
    simpa using tendsto_box (P := P) (integrable_const (1:ℝ))
  have hx := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := (2:ℝ))).mul hl).mul (tendsto_box hdi))
    ((tendsto_box (hi.integrable (by norm_num))).pow 2)
    ((eventually_gt_atTop (0:ℝ)).mono fun r hr => second_variation hr hk hp hf hc hG hd' hslack)
  unfold D at hx
  rw [integral_div, integral_sub (f := fun x => f x ^ 2 - U x)
    (hi.integrable_sq.sub hui) (integrable_const ε),
    integral_sub hi.integrable_sq hui, integral_const, probReal_univ, one_smul] at hx
  unfold ε at hx he
  linarith

end Orient.Couple
