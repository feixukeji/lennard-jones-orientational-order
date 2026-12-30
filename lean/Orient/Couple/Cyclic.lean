import Orient.Couple.Plans
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Permuting a finite i.i.d. sample on the event of strict improvement. -/
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {ι : Type} [Fintype ι]
  {P Q : Measure (Vec d)} {J : Measure (Vec d × Vec d)}

private lemma support_pi [IsProbabilityMeasure J] {z : ι → Vec d × Vec d}
    (hz : ∀ i, z i ∈ J.support) : z ∈ (Measure.pi fun _ : ι => J).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [ball_pi _ hr, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((Measure.mem_support_iff_forall _).mp (hz i) _ (ball_mem_nhds _ hr)).ne')

private lemma empirical_map [IsProbabilityMeasure J] [Nonempty ι]
    (f : (Vec d × Vec d) → Vec d) (hf : Measurable f)
    (T : ι → (ι → Vec d × Vec d) → Vec d × Vec d) (hT : ∀ i, Measurable (T i))
    (he : ∀ x, ∃ σ : Equiv.Perm ι, ∀ i, f (T i x) = f (x (σ i))) :
    let M := Measure.pi (fun _ : ι => J)
    ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, M.map (T i) : Measure (Vec d × Vec d)).map f = J.map f := by
  classical
  intro M
  have ho : 0 < Fintype.card ι := Fintype.card_pos
  ext s hs
  let S := f ⁻¹' s
  have hS : MeasurableSet S := hf hs
  rw [Measure.map_apply hf hs, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  change (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, M.map (T i) S = _
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  have hi (R : (ι → Vec d × Vec d) → Vec d × Vec d) (hR : Measurable R) :
      M.map R S = ∫⁻ x, g (R x) ∂M := by
    rw [← lintegral_map hg hR]
    simp [g, lintegral_indicator hS]
  have hsum : ∑ i, M.map (T i) S = ∑ i : ι, M.map (Function.eval i) S := by
    simp_rw [hi _ (hT _), hi _ (measurable_pi_apply _)]
    rw [← lintegral_finsetSum _ (f := fun i x => g (T i x)) (fun i _ => hg.comp (hT i)),
      ← lintegral_finsetSum _ (f := fun i (x : ι → Vec d × Vec d) => g (x i))
        (fun i _ => hg.comp (measurable_pi_apply i))]
    apply lintegral_congr_ae
    refine Eventually.of_forall fun x => ?_
    obtain ⟨σ,hσ⟩ := he x
    apply Eq.trans _ (Equiv.sum_comp σ (fun i => g (x i)))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g, indicator, S, hσ]
  rw [hsum]
  have hmap (i : ι) : M.map (Function.eval i) = J := (measurePreserving_eval _ i).map_eq
  simp only [hmap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul, Measure.map_apply hf hs]

abbrev sqCost (z : Vec d × Vec d) := ‖z.1 - z.2‖^2

lemma cost_integrable (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hj : Coupled P Q J) :
    Integrable sqCost J := by
  exact ((hp.comp_measurePreserving (fst_mp hj)).sub
    (hq.comp_measurePreserving (snd_mp hj))).norm.integrable_sq

lemma optimal_permute [IsProbabilityMeasure P] [Nonempty ι]
    (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hj : Coupled P Q J)
    (hopt : ∀ J', Coupled P Q J' → cost J ≤ cost J')
    (z : ι → Vec d × Vec d) (hz : ∀ i, z i ∈ J.support) (σ : Equiv.Perm ι) :
    ∑ i, sqCost (z i) ≤ ∑ i, sqCost ((z (σ i)).1, (z i).2) := by
  classical
  have := prob_of_coupled hj
  let M := Measure.pi fun _ : ι => J
  let F := fun x : ι → Vec d × Vec d => ∑ i, sqCost (x i)
  let G := fun x : ι → Vec d × Vec d => ∑ i, sqCost ((x (σ i)).1, (x i).2)
  have cf : Continuous F := by unfold F sqCost; fun_prop
  have cg : Continuous G := by unfold G sqCost; fun_prop
  let T := fun i (x : ι → Vec d × Vec d) =>
    if G x < F x then ((x (σ i)).1,(x i).2) else x i
  have ht (i) : Measurable (T i) := Measurable.ite (measurableSet_lt cg.measurable cf.measurable)
    (by fun_prop) (by fun_prop)
  let L : Measure (Vec d × Vec d) := (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, M.map (T i)
  have hl : Coupled P Q L := by
    constructor
    · refine (empirical_map _ measurable_fst T ht ?_).trans hj.1
      intro x
      by_cases h : G x < F x
      · exact ⟨σ, fun _ => by simp [T,h]⟩
      · exact ⟨Equiv.refl _, fun _ => by simp [T,h]⟩
    · refine (empirical_map _ measurable_snd T ht ?_).trans hj.2
      exact fun x => ⟨Equiv.refl _,fun _ => by simp [T]; split <;> rfl⟩
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hi := cost_integrable hp hq hl
  unfold L at hi
  rw [integrable_smul_measure (by simp) (by finiteness), integrable_finsetSum_measure] at hi
  have cm : Measurable (@sqCost d) := by unfold sqCost; fun_prop
  have hif (i : ι) : Integrable (fun x => sqCost (x i)) M :=
    (measurePreserving_eval (fun _ : ι => J) i).integrable_comp_of_integrable
      (cost_integrable hp hq hj)
  have hit (i : ι) : Integrable (fun x => sqCost (T i x)) M :=
    (integrable_map_measure cm.aestronglyMeasurable (ht i).aemeasurable).mp (hi i (Finset.mem_univ i))
  have hF : Integrable F M := integrable_finsetSum _ fun i _ => hif i
  have hmin : (fun x => min (G x) (F x)) = fun x => ∑ i, sqCost (T i x) := by
    funext x
    by_cases h : G x < F x
    · simp only [min_eq_left h.le, T, ite_eq_left h]; rfl
    · simp only [min_eq_right (not_lt.mp h), T, ite_eq_right h]; rfl
  have hI : Integrable (fun x => min (G x) (F x)) M :=
    hmin.symm ▸ (show Integrable (fun x => ∑ i, sqCost (T i x)) M from
      integrable_finsetSum _ fun i _ => hit i)
  have hc : (∫ x, F x ∂M) = (Fintype.card ι : ℝ) * cost J := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => hif i)]
    have he (i : ι) : (∫ x, sqCost (x i) ∂M) = cost J := by
      have hm : M.map (Function.eval i) = J := (measurePreserving_eval _ i).map_eq
      exact (integral_map (measurable_pi_apply i).aemeasurable cm.aestronglyMeasurable).symm.trans
        (by rw [hm]; rfl)
    simp [he]
  have hle : (∫ x, F x ∂M) ≤ ∫ x, min (G x) (F x) ∂M := by
    rw [hc, hmin, integral_finsetSum _ (fun i _ => hit i)]
    have h := hopt L hl
    change cost J ≤ ∫ z, sqCost z ∂L at h
    unfold L at h
    rw [integral_smul_measure, integral_finsetSum_measure hi,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul] at h
    simp_rw [integral_map (ht _).aemeasurable cm.aestronglyMeasurable] at h
    exact (le_inv_mul_iff₀ (by positivity : (0:ℝ) < Fintype.card ι)).mp h
  have hae := (integral_eq_iff_of_ae_le hI hF
    (Eventually.of_forall fun _ => min_le_right _ _)).mp
    (le_antisymm (integral_mono hI hF fun _ => min_le_right _ _) hle)
  have he : min (G z) (F z) = F z :=
    Measure.support_subset_of_isClosed (isClosed_eq (cg.min cf) cf) hae (support_pi hz)
  exact min_eq_right_iff.mp he

end Orient.Couple
