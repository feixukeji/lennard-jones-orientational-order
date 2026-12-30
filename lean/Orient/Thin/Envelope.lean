import Orient.Thin.Ruelle
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! An integrable bound on the interaction of a distinguished particle
with a gas of rejected particles. Its integral is uniform on all tori. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {p : Period} {m n β : ℝ}

def envelope (n : ℝ) (p : Period) (x : Plane) := ∑' v, kd n (x+p.shift v)

lemma envelope_sum (hp : 4 < p.L) (hn : 2 < n) (x : Plane) :
    Summable fun v => kd n (x+p.shift v) := by
  refine Summable.of_nonneg_of_le (fun _ => (kd_pos _ _).le) ?_
    ((shift_summable hp hn).mul_left ((1+‖x‖)^n))
  intro v
  refine kd_le_of (by linarith) (by positivity) ?_
  have h := norm_sub_le (x+p.shift v) x
  rw [add_sub_cancel_left] at h
  linarith [mul_nonneg (norm_nonneg x) (norm_nonneg (x+p.shift v))]

lemma envelope_nonneg (n : ℝ) (p : Period) (x : Plane) : 0 ≤ envelope n p x :=
  tsum_nonneg fun _ => (kd_pos _ _).le

lemma envelope_bound (hn : 2 < n) : ∃ K : ℝ, 0 < K ∧ ∀ p : Period, 4 < p.L →
    ∀ x, envelope n p x ≤ K := by
  obtain ⟨K,hK,h⟩ := packing_field hn
  refine ⟨K,hK,fun p hp x => ?_⟩
  have hz : (0 : Plane) ∈ p.domain :=
    ⟨0,⟨le_rfl,zero_lt_one⟩,0,⟨le_rfl,zero_lt_one⟩,by simp⟩
  have hs : Spaced 1 (p.lift (sg 0)) := by
    apply lift_spaced (by linarith)
    intro a ha b hb hne
    have ha' := ha.1
    have hb' := hb.1
    rw [sg_carrier,mem_singleton_iff] at ha' hb'
    exact (hne (ha'.trans hb'.symm)).elim
  have hb := h one_pos le_rfl hs (-x)
  have h0 : p.base (sg 0) = sg 0 := Config.ext' (inter_eq_left.mpr
    (by rw [sg_carrier]; exact singleton_subset_iff.mpr hz))
  rw [Exp.nb,p.integral_lift,h0,sg,lintegral_cf (fun _ _ _ => Subsingleton.elim _ _)] at hb
  simp only [Fin.sum_univ_one,zero_add,one_pow,div_one] at hb
  apply (ENNReal.ofReal_le_ofReal_iff hK.le).mp
  rw [envelope,ENNReal.ofReal_tsum_of_nonneg (fun _ => (kd_pos _ _).le) (envelope_sum hp hn x)]
  simpa only [show ∀ y : Plane, -x-y=-(x+y) from fun y => by abel,kd_neg] using hb

lemma envelope_test (hp : 4 < p.L) (hn : 2 < n) (a : Plane) :
    Test p (fun y => envelope n p (a-y)) ∧
      (∫ y in p.domain, envelope n p (a-y)) = ∫ y, kd n y := by
  have hk : Integrable (kd n) volume :=
    integrable_one_add_norm (by simpa [Plane] using hn)
  have hm : Measurable fun y => envelope n p (a-y) :=
    Measurable.tsum fun v => (measurable_kd n).comp ((measurable_const.sub measurable_id).add_const _)
  let H := fun v y => p.domain.indicator
    (fun z => ENNReal.ofReal (kd n (a-z+p.shift v))) y
  have mh (v) : Measurable (H v) :=
    (((measurable_kd n).comp ((measurable_const.sub measurable_id).add_const _)).ennreal_ofReal).indicator
      p.measurable_domain
  have h1 : (∫⁻ y in p.domain, ENNReal.ofReal (envelope n p (a-y))) =
      ENNReal.ofReal (∫ y, kd n y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall fun _ => (kd_pos _ _).le),
      ← lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (kd n z)) a]
    simp only [envelope,ENNReal.ofReal_tsum_of_nonneg (fun _ => (kd_pos _ _).le)
      (envelope_sum hp hn _)]
    have m1 (v) : Measurable fun y => ENNReal.ofReal (kd n (a-y+p.shift v)) :=
      ((measurable_kd n).comp ((measurable_const.sub measurable_id).add_const _)).ennreal_ofReal
    rw [lintegral_tsum (fun v => (m1 v).aemeasurable)]
    have e' (v) : (∫⁻ y in p.domain, ENNReal.ofReal (kd n (a-y+p.shift v))) =
        ∫⁻ z, H v (z+p.shift v) := by
      rw [lintegral_add_right_eq_self]; exact (lintegral_indicator p.measurable_domain _).symm
    simp_rw [e']
    have m2 (v) : Measurable fun z => H v (z+p.shift v) := (mh v).comp (measurable_id.add_const _)
    rw [← lintegral_tsum (fun v => (m2 v).aemeasurable)]
    refine lintegral_congr fun z => ?_
    rw [tsum_eq_single (-p.index z)]
    · have hz : z+p.shift (-p.index z) ∈ p.domain := by
        rw [p.shift_neg,← sub_eq_add_neg]; exact p.fold_mem z
      unfold H
      rw [indicator_of_mem hz,show a-(z+p.shift (-p.index z))+p.shift (-p.index z)=a-z by abel]
    intro v hv
    refine indicator_of_notMem (fun h => hv ?_) _
    have h' : z-p.shift (-v) ∈ p.domain := by rw [p.shift_neg,sub_neg_eq_add]; exact h
    rw [← (p.mem_domain_iff z _).mp h',neg_neg]
  have hi : IntegrableOn (fun y => envelope n p (a-y)) p.domain :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => envelope_nonneg _ _ _)).mp (by rw [h1]; exact ENNReal.ofReal_ne_top)
  refine ⟨⟨hm,fun _ => envelope_nonneg _ _ _,hi⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => envelope_nonneg _ _ _) hm.aestronglyMeasurable,h1,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (kd_pos _ _).le)]

lemma full_lower (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) {D : ℝ}
    (hD : ∀ r, 0 ≤ r → -(D*(1+r)^(-n)) ≤ Gen.V m n r) (x : Plane) :
    -(D * envelope n p x) ≤ fullSum m n p x := by
  have h0 : ∀ᶠ v in cofinite, 1/2 ≤ ‖x+p.shift v‖ := by
    apply eventually_cofinite.mpr
    have h := finite_lattice p.pos (A := Metric.closedBall 0 (1/2)) Metric.isBounded_closedBall
      ((rotP p.angle).symm x)
    refine h.subset fun v hv => ?_
    change triPoint p.L v + _ ∈ Metric.closedBall 0 (1/2)
    rw [mem_closedBall_zero_iff,← (rotP p.angle).norm_map,map_add,
      LinearIsometryEquiv.apply_symm_apply,add_comm]
    exact (not_le.mp hv).le
  have hV : Summable fun v => Gen.V m n ‖x+p.shift v‖ :=
    (cutV_summable hp hn hm x).congr_cofinite (h0.mono fun _ hv => cutV_eq m n hv)
  unfold envelope fullSum
  rw [← tsum_mul_left,← tsum_neg]
  exact ((envelope_sum hp hn x).mul_left D).neg.tsum_le_tsum
    (fun _ => hD _ (norm_nonneg _)) hV

lemma envelope_near (hp : 4 < p.L) (hn : 2 < n) {a y : Plane} (h : d p a y < 1) :
    1 ≤ (2:ℝ)^n * envelope n p (a-y) := by
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt (f := fun v => ‖a-y+p.shift v‖) h
  have hl : (2:ℝ)^(-n) ≤ kd n (a-y+p.shift v) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hl
  rw [← inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^n),mul_one]
  exact hl.trans ((envelope_sum hp hn _).le_tsum v fun _ _ => (kd_pos _ _).le)

end Orient.Thin
