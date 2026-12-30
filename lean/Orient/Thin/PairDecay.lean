import Orient.Thin.FieldTest

/-! A spatially decaying bound for a distinguished pair, retaining one
unit of inverse temperature to control the singularity at coincidence. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ContDiff ENNReal
namespace Orient.Thin
variable {p : Period} {a m n : ℝ}

lemma powerSum_grad (ha : 2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x,
      ‖fderiv ℝ (powerSum a p) x‖ ≤ C * envelope a p x := by
  obtain ⟨C,hC,h⟩ := cutPower_bound (by linarith : 0 < a) 1
  refine ⟨C,hC,fun p hp x => ?_⟩
  let S := Metric.ball (0 : Plane) (‖x‖+1)
  have hx : x ∈ S := by rw [show S = Metric.ball _ _ from rfl,Metric.mem_ball,dist_zero_right]; linarith
  let f := fun (z : Plane) v => cutPower a (z+p.shift v)
  let D := fun z v => fderiv ℝ (fun u => f u v) z
  have hd (v) (z) : HasFDerivAt (fun u => f u v) (D z v) z :=
    (((cutPower_smooth a).comp (contDiff_id.add contDiff_const)).differentiable
      (by simp) z).hasFDerivAt
  have hi (z) : Integrable (f z) Measure.count :=
    integrable_count_iff.mpr (cut_summable hp ha z).norm
  obtain ⟨B,hB,hb⟩ := shifted_bound hp ha 1 (show 0 < ‖x‖+1 by positivity)
  have hb' (v) (z) (hz : z ∈ S) : ‖D z v‖ ≤ B v := by
    simpa only [norm_iteratedFDeriv_one] using hb v z hz
  have hD : HasFDerivAt (fun z => ∫ v, f z v ∂Measure.count)
      (∫ v, D x v ∂Measure.count) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D)
      (Metric.isOpen_ball.mem_nhds hx)
      (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi x)
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hb')
      (integrable_count_iff.mpr hB.norm) (Eventually.of_forall fun v z _ => hd v z)
  have he : (fun z => ∫ v, f z v ∂Measure.count) = powerSum a p := by
    funext z
    rw [integral_countable (hi z)]
    simp [f,powerSum]
  rw [he] at hD
  rw [hD.fderiv]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hD' : Integrable (D x) Measure.count :=
    (integrable_count_iff.mpr hB.norm).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun v => hb' v x hx)
  rw [integral_countable hD'.norm]
  simp
  rw [envelope,← tsum_mul_left]
  refine (integrable_count_iff.mp hD').tsum_le_tsum (fun v => ?_)
    ((envelope_sum hp ha x).mul_left C)
  have h1 := h (x+p.shift v)
  rw [← iteratedFDeriv_comp_add_right,norm_iteratedFDeriv_one] at h1
  exact h1

lemma envelope_antitone (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (x : Plane) :
    envelope m p x ≤ envelope n p x := by
  exact (envelope_sum hp (hn.trans hm) x).tsum_le_tsum (fun v =>
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) (by linarith))
    (envelope_sum hp hn x)

lemma cutSum_grad (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x,
      ‖fderiv ℝ (cutSum m n p) x‖ ≤ C * envelope n p x := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hd : 0 < m-n := by linarith
  obtain ⟨A,hA,ha⟩ := powerSum_grad (hn.trans hm)
  obtain ⟨B,hB,hb⟩ := powerSum_grad hn
  refine ⟨(m-n)⁻¹ * (n*A + m*B),by positivity,fun p hp x => ?_⟩
  have he : cutSum m n p = fun z => (m-n)⁻¹ * (n * powerSum m p z - m * powerSum n p z) := by
    funext z
    unfold cutSum cutV powerSum
    rw [tsum_div_const, (((cut_summable hp (hn.trans hm) z).mul_left n).tsum_sub
      ((cut_summable hp hn z).mul_left m)),tsum_mul_left,tsum_mul_left,div_eq_inv_mul]
  have dm := (powerSum_smooth hp (hn.trans hm)).differentiable (by simp) x
  have dn := (powerSum_smooth hp hn).differentiable (by simp) x
  have dd : DifferentiableAt ℝ (fun z => n * powerSum m p z - m * powerSum n p z) x :=
    (dm.const_mul n).sub (dn.const_mul m)
  rw [he,fderiv_const_mul dd,
    fderiv_fun_sub (dm.const_mul n) (dn.const_mul m),fderiv_const_mul dm,fderiv_const_mul dn,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn0.le,Real.norm_of_nonneg hm0.le,
    mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((ha p hp x).trans
    (mul_le_mul_of_nonneg_left (envelope_antitone hp hn hm x) hA.le)) hn0.le)
      (mul_le_mul_of_nonneg_left (hb p hp x) hm0.le)

lemma cutSum_lower (hn : 2 < n) (hm : n < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L → ∀ x, -C ≤ cutSum m n p x := by
  obtain ⟨D,hD,hV,_⟩ := V_bounds hn hm
  obtain ⟨K,hK,h⟩ := envelope_bound hn
  refine ⟨D*K,by positivity,fun p hp x => ?_⟩
  refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (h p hp x) hD.le)) ?_
  unfold envelope cutSum
  rw [← tsum_mul_left,← tsum_neg]
  refine ((envelope_sum hp hn x).mul_left D).neg.tsum_le_tsum (fun v => ?_)
    (cutV_summable hp hn hm x)
  let z := x+p.shift v
  have e : cutV m n z = Real.smoothTransition (4*‖z‖-1) * Gen.V m n ‖z‖ := by
    unfold cutV cutPower Gen.V; ring
  change -(D * kd n z) ≤ cutV m n z
  rw [e]
  have hl : -(D * kd n z) ≤ Gen.V m n ‖z‖ := hV _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.smoothTransition.nonneg _))
  exact le_mul_of_le_one_left (neg_nonpos.mpr (mul_nonneg hD.le (kd_pos _ _).le))
    (Real.smoothTransition.le_one _)

end Orient.Thin
