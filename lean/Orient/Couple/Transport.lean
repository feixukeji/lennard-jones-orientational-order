import Orient.Couple.Resolvent
import Orient.Couple.Spectral
import Orient.Couple.EntropyBounds

/-! Use one midpoint field for every contraction and every interpolation time. -/
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {P Q : Measure (Vec d)} {J : Measure (Vec d × Vec d)}
  {H K : ℝ} {V : Vec d → Vec d}

private abbrev I (d : ℕ) := ContinuousLinearMap.id ℝ (Vec d)
private def deform (V : Vec d → Vec d) (A : EndL d) (m : Vec d) := m + A (V m)

private lemma deform_lip (hv : LipschitzWith 1 V) (A : EndL d) :
    LipschitzWith (1 + ‖A‖₊ * 1) (deform V A) :=
  LipschitzWith.id.add (A.lipschitzWith.comp hv)

private lemma deform_anti (hv : LipschitzWith 1 V) {A : EndL d} (ha : ‖A‖ < 1) :
    AntilipschitzWith ((1:ℝ≥0)⁻¹ - ‖A‖₊ * 1)⁻¹ (deform V A) := by
  apply AntilipschitzWith.id.add_lipschitzWith (A.lipschitzWith.comp hv)
  rw [mul_one, inv_one]
  exact_mod_cast ha

private lemma jac_deform {x : Vec d} (hd : DifferentiableAt ℝ V x) (A : EndL d) :
    jac (deform V A) x = factor (A.comp (fderiv ℝ V x)) := by
  have h : HasFDerivAt (deform V A) (I d + A.comp (fderiv ℝ V x)) x :=
    (hasFDerivAt_id x).add (A.hasFDerivAt.comp x hd.hasFDerivAt)
  rw [jac,h.fderiv]
  rfl

private lemma map_deform (hv : LipschitzWith 1 V)
    (he : ∀ z ∈ J.support, V (mid z) = (2:ℝ)⁻¹ • (z.1-z.2)) (A : EndL d) :
    (J.map mid).map (deform V A) = J.map (mix A) := by
  rw [Measure.map_map (deform_lip hv A).continuous.measurable (by unfold mid; fun_prop)]
  apply Measure.map_congr
  filter_upwards [Measure.support_mem_ae (μ := J)] with z hz
  rw [Function.comp_apply,deform,he z hz,map_smul,mid,mix,← smul_add]

lemma mix_second (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hj : Coupled P Q J)
    (A : EndL d) : MemLp id 2 (J.map (mix A)) := by
  have hx : MemLp Prod.fst 2 J := hp.comp_measurePreserving (fst_mp hj)
  have hy : MemLp Prod.snd 2 J := hq.comp_measurePreserving (snd_mp hj)
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable (by unfold mix; fun_prop)]
  exact ((hx.add hy).add (A.lipschitzWith.comp_memLp (map_zero _) (hx.sub hy))).const_smul
    ((2:ℝ)⁻¹)

private lemma mix_left : mix (I d) = Prod.fst := by
  funext z
  simp only [mix,I,ContinuousLinearMap.id_apply]
  module

private lemma mix_right : mix (-(I d)) = Prod.snd := by
  funext z
  simp only [mix,I,neg_apply,ContinuousLinearMap.id_apply]
  module

private lemma mix_time (t : ℝ) :
    mix ((1-2*t) • I d) = (interpolate t : Vec d × Vec d → Vec d) := by
  funext z
  simp only [mix,interpolate,I,smul_apply,ContinuousLinearMap.id_apply]
  module

private lemma jac_endpoints {x : Vec d} (hd : DifferentiableAt ℝ V x) :
    jac (deform V (I d)) x = factor (fderiv ℝ V x) ∧
    jac (deform V (-(I d))) x = factor (-fderiv ℝ V x) := by
  rw [jac_deform hd, jac_deform hd]
  exact ⟨rfl,by rw [show (-I d).comp (fderiv ℝ V x) = -fderiv ℝ V x by ext; simp [I]]⟩

private lemma entropy_ac (hp : HasEntropy P H) : P ≪ volume := by
  obtain ⟨_,_,p,_,_,h,_⟩ := hp
  rw [h]
  exact withDensity_absolutelyContinuous _ _

theorem entropy_optimal (hp : HasEntropy P H) (hq : HasEntropy Q K)
    (hj : Coupled P Q J) (hopt : ∀ J', Coupled P Q J' → cost J ≤ cost J') :
    (∀ A : EndL d, ‖A‖ < 1 →
      ∃ H' K', HasEntropy (J.map (mix A)) H' ∧ HasEntropy (J.map (mix (-A))) K' ∧
        H + K ≤ H' + K') ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∃ h, HasEntropy (J.map (interpolate t)) h ∧ (1-t)*H+t*K ≤ h := by
  have := hp.1
  have := prob_of_coupled hj
  obtain ⟨V,hv,he,hs⟩ := midpoint_field hp.2.1 hq.2.1 hj hopt
  let R := J.map mid
  have hm (A : EndL d) : R.map (deform V A) = J.map (mix A) := map_deform hv he A
  have hl : R.map (deform V (I d)) = P := by rw [hm,mix_left,hj.1]
  have hr : R.map (deform V (-(I d))) = Q := by rw [hm,mix_right,hj.2]
  have hac : R ≪ volume := ac_of_lipschitz_map (deform_lip hv (I d)) (by
    rw [hl]; exact entropy_ac hp)
  obtain ⟨r,hρ⟩ := density_exists hac
  have h₁ := input_of_entropy (deform_lip hv (I d)) hρ (H := H) (by rw [hl]; exact hp)
  have h₂ := input_of_entropy (deform_lip hv (-(I d))) hρ (H := K) (by rw [hr]; exact hq)
  have out (A : EndL d) (ha : ‖A‖ < 1) : Output R r (deform V A) := by
    apply output_of_injective (deform_lip hv A) (deform_anti hv ha) hρ
    have hi := mix_second hp.2.1 hq.2.1 hj A
    rw [← hm, memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (deform_lip hv A).continuous.aemeasurable] at hi
    exact hi
  have hd : ∀ᵐ x ∂R, DifferentiableAt ℝ V x := hac.ae_le hv.ae_differentiableAt
  have hn (x : Vec d) : ‖fderiv ℝ V x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hv
  constructor
  · intro A ha
    rw [← hm, ← hm (-A)]
    apply entropy_pair h₁ h₂ (out A ha) (out (-A) (by rwa [norm_neg]))
    filter_upwards [hd] with x hx
    rw [(jac_endpoints hx).1,(jac_endpoints hx).2,jac_deform hx,jac_deform hx]
    exact factor_pair (hs x hx) (hn x) ha
  intro t ht
  rcases ht.1.eq_or_lt with ht₀|ht₀
  · subst t
    have ht' : (interpolate 0 : Vec d × Vec d → Vec d) = Prod.fst := by
      funext z; simp [interpolate]
    rw [ht',hj.1]
    exact ⟨H,hp,by simp⟩
  rcases ht.2.eq_or_lt with ht₁|ht₁
  · subst t
    have ht' : (interpolate 1 : Vec d × Vec d → Vec d) = Prod.snd := by
      funext z; simp [interpolate]
    rw [ht',hj.2]
    exact ⟨K,hq,by simp⟩
  have ht' : ‖(1-2*t) • I d‖ < 1 := by
    apply lt_of_le_of_lt (ContinuousLinearMap.opNorm_smul_le _ _)
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    rw [Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  rw [← mix_time, ← hm]
  apply entropy_segment h₁ h₂ (out _ ht') ht
  filter_upwards [hd] with x hx
  rw [(jac_endpoints hx).1,(jac_endpoints hx).2,jac_deform hx,
    show ((1-2*t) • I d).comp (fderiv ℝ V x) = (1-2*t) • fderiv ℝ V x by ext; simp [I]]
  exact fun h₃ h₄ => factor_log (hs x hx) (hn x) h₃ h₄ ht

end Orient.Couple
