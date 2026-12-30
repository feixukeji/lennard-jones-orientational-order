import SunHu.Setwise

/-! Selection of a subsequence on the space of locally finite simple
configurations. Compatibility is recovered by testing two windows. -/
open LJ LJ.Local Set MeasureTheory Topology Filter
open scoped ENNReal NNReal
noncomputable section
namespace SunHu.Spec

def Controlled (Q : ℕ → Measure Config) : Prop :=
  ∀ n : ℕ, EventuallyDominated (fun j => (Q j).map (fun X => trim X n))

def viewPair (m n : ℕ) (w : Paths) : Words × Words := (w m,w n)

theorem view_cont (m n : ℕ) : Continuous (viewPair m n) :=
  (continuous_apply _).prodMk (continuous_apply _)

variable {Q : ℕ → Measure Config} [∀ j, IsProbabilityMeasure (Q j)]
def compactLaw (Q : ℕ → Measure Config) [∀ j, IsProbabilityMeasure (Q j)] (j : ℕ) :=
  ProbabilityMeasure.map (⟨Q j,inferInstance⟩ : ProbabilityMeasure Config) record

theorem view_controlled (h : Controlled Q) {m n : ℕ} (e : n ≤ m) :
    EventuallyDominated (fun j =>
      ((compactLaw Q j).map (viewPair m n) : Measure (Words × Words))) := by
  let f := fun X => (encode X,record X n)
  have mf : Measurable f := encode_meas.prodMk ((measurable_pi_apply n).comp record_meas)
  have eq : viewPair m n ∘ record = f ∘ (fun X => trim X m) := by
    funext X
    simp only [Function.comp_apply,f,viewPair,record,trim_trim X e]
  intro ε hp
  obtain ⟨ν,fin,t⟩ := h m ε hp
  refine ⟨ν.map f,inferInstance,?_⟩
  intro A a
  filter_upwards [t _ (mf a)] with j hj
  change ((Q j).map record).map (viewPair m n) A ≤ _
  rw [Measure.map_map (view_cont _ _).measurable record_meas,eq,
    ←Measure.map_map mf (trim_meas m),Measure.map_apply mf a,Measure.map_apply mf a]
  exact hj

variable {R : ProbabilityMeasure Paths}
theorem compatible_limit (h : Controlled Q)
    (t : Tendsto (compactLaw Q) atTop (𝓝 R)) :
    ∀ᵐ w ∂(R:Measure Paths), Compatible w := by
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => ae_all_iff.mpr fun e => ?_
  have c := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t (view_cont m n)
  have a := (match_meas m n).compl
  have z (j) : ((compactLaw Q j).map (viewPair m n) : Measure (Words × Words))
      (matchPair m n)ᶜ = 0 := by
    have u : record ⁻¹' (viewPair m n ⁻¹' (matchPair m n)ᶜ) = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun X k => k (record_compatible X m n e)
    change ((Q j).map record).map _ _ = _
    rw [Measure.map_apply (view_cont _ _).measurable a,Measure.map_apply record_meas
      ((view_cont _ _).measurable a),u,measure_empty]
  have b := lower c (view_controlled h e) a
  simp only [z,liminf_const,nonpos_iff_eq_zero] at b
  rw [ae_iff]
  exact (Measure.map_apply (view_cont _ _).measurable a).symm.trans b

theorem read_local {f : Config → ℝ} {r : ℝ}
    (h : ∀ X Y, Agrees r X Y → f X = f Y) {n : ℕ} (e : r ≤ (n:ℝ)) (X : Config) :
    f (trim X n) = f X := by
  apply h
  intro x hx
  rw [trim,Config.inn_carrier]
  exact and_iff_left (mem_closedBall_zero_iff.mpr (hx.trans e))

theorem law_limit_local (h : Controlled Q)
    (t : Tendsto (compactLaw Q) atTop (𝓝 R)) :
    LocalLimit Q ((R:Measure Paths).map rebuild) := by
  rintro f m ⟨C,b⟩ ⟨r,u⟩
  obtain ⟨n,e⟩ := exists_nat_gt r
  let g := fun p : Words × Words => f (decode p.1)
  have mg : Measurable g := m.comp (decode_meas.comp measurable_fst)
  have v := view_cont n n
  have c := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t v
  have a := test_limit c (view_controlled h le_rfl) mg (C:=C) (fun _ => b _)
  have shift (j) : ∫ p, g p ∂((compactLaw Q j).map (viewPair n n):Measure (Words × Words)) =
      ∫ X, f X ∂Q j := by
    change (∫ p, g p ∂((Q j).map record).map (viewPair n n)) = _
    rw [Measure.map_map v.measurable record_meas,integral_map
      (v.measurable.comp record_meas).aemeasurable mg.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun X =>
      (congrArg f (read_exact X n)).trans (read_local u e.le X))
  have fin : (∫ p, g p ∂(R.map (viewPair n n):Measure (Words × Words))) =
      ∫ X, f X ∂(R:Measure Paths).map rebuild := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map v.measurable.aemeasurable
      mg.aestronglyMeasurable,integral_map rebuild_meas.aemeasurable m.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [compatible_limit h t] with w hw
    exact (congrArg f (rebuild_trim hw n)).symm.trans (read_local u e.le _)
  simpa only [shift,fin] using a

theorem extract (h : Controlled Q) :
    ∃ (φ : ℕ → ℕ) (P : Measure Config), StrictMono φ ∧ IsProbabilityMeasure P ∧
      LocalLimit (Q ∘ φ) P := by
  obtain ⟨R,φ,u,t⟩ := CompactSpace.tendsto_subseq (compactLaw Q)
  let : ∀ i, IsProbabilityMeasure ((Q ∘ φ) i) := fun i =>
    inferInstanceAs (IsProbabilityMeasure (Q (φ i)))
  refine ⟨φ,_,u,(R.map rebuild).prop,law_limit_local (Q:=Q ∘ φ) (R:=R) ?_ t⟩
  exact fun n => (h n).subseq u.tendsto_atTop

end SunHu.Spec

