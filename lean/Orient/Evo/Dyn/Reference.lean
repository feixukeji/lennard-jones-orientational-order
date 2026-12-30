import Orient.Evo.Dyn.LawMeas
import Orient.Evo.Dyn.Poisson

/-! A fixed measure for differentiation and Tonelli. Using the disjoint
union of marked tuples avoids any choice of σ-algebra on clouds. -/
noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

abbrev Tag (k : ℕ) := Σ n : ℕ, Fin n → Word k
abbrev Sample (k : ℕ) := Σ i : Tag k, Fin i.1 → Plane

variable {k : ℕ} {B : Set Plane}

def draw (a : Sample k) := marks a.2 a.1.2
def refMeasure (k : ℕ) (B : Set Plane) : Measure (Sample k) :=
  Measure.sum fun i : Tag k => (i.1.factorial:ℝ≥0∞)⁻¹ •
    ((volume.restrict (lb (Fin i.1) B)).map (Sigma.mk (β := fun j : Tag k => Fin j.1 → Plane) i))

instance ref_sfinite : SFinite (refMeasure k B) := by
  unfold refMeasure
  infer_instance

lemma sample_meas {α : Type} [MeasurableSpace α] {f : Sample k → α}
    (m : ∀ i : Tag k, Measurable (fun x : Fin i.1 → Plane => f ⟨i,x⟩)) : Measurable f := by
  intro A ha
  exact MeasurableSpace.measurableSet_iInf.mpr fun i => m i ha

lemma tag_meas (i : Tag k) :
    Measurable (Sigma.mk (β := fun j : Tag k => Fin j.1 → Plane) i) :=
  measurable_iff_le_map.mpr (iInf_le _ i)

def particle (j : ℕ) (x : Sample k) : Particle :=
  if h : j < x.1.1 then (x.2 ⟨j,h⟩,bits (x.1.2 ⟨j,h⟩)) else (0,∅)

lemma draw_many : Many (draw (k := k)) := by
  have m (j : ℕ) : Measurable (particle (k := k) j) := by
    apply sample_meas
    intro i
    by_cases h : j < i.1
    · simp only [particle,h,↓reduceDIte]
      exact (show Measurable (fun x : Fin i.1 → Plane => x ⟨j,h⟩) from
        measurable_pi_apply _).prodMk (measurable_const (a := bits (i.2 ⟨j,h⟩)))
    simp only [particle,h,↓reduceDIte]
    exact measurable_const
  have n : Measurable (fun x : Sample k => x.1.1) := by
    apply sample_meas
    exact fun i => measurable_const (a := i.1)
  have e (x : Sample k) (y : Particle) :
      y ∈ draw x ↔ ∃ j, j < x.1.1 ∧ particle j x = y := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨_,i.isLt,by simp [particle]⟩
    rintro ⟨j,h,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨j,h⟩,Finset.mem_univ _,by simp [particle,h]⟩
  intro α _ f hf
  constructor
  · intro y hy
    simp only [Finset.mem_coe,e]
    exact ex_meas fun j => (measurableSet_lt measurable_const (n.comp hf)).inter
      (measurableSet_eq_fun ((m j).comp hf) hy)
  refine ⟨ℕ,inferInstance,fun j => particle j ∘ f,fun j => (m j).comp hf,?_⟩
  intro x y hy
  obtain ⟨j,_,t⟩ := (e _ _).mp hy
  exact ⟨j,t⟩

def Borel (f : Cloud → ℝ≥0∞) :=
  ∀ (α : Type) [MeasurableSpace α] {X : α → Cloud}, Many X → Measurable fun a => f (X a)

lemma Borel.sector {f : Cloud → ℝ≥0∞} (m : Borel f) (k : ℕ) (B : Set Plane) :
    SectorMeas k B f :=
  fun _ => (Finset.measurable_fun_sum _ fun w _ => m _ (many_marks measurable_id w)).aemeasurable

lemma reference_apply {f : Cloud → ℝ≥0∞} (m : Borel f) (k : ℕ) (B : Set Plane) :
    ∫⁻ x, f (draw x) ∂refMeasure k B = integrate k B f := by
  rw [refMeasure,lintegral_sum_measure,ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  change _ = (n.factorial:ℝ≥0∞)⁻¹ * labelled k (Fin n) B f
  unfold labelled total
  rw [lintegral_finsetSum Finset.univ (f := fun (w : Fin n → Word k) (x : Fin n → Plane) =>
    f (marks x w)) (fun w _ => m _ (many_marks measurable_id w)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_smul_measure,lintegral_map (m _ draw_many) (tag_meas _)]
  rfl

lemma reference_comm {A : Set Plane} (k : ℕ) (B : Set Plane) {f : Plane → Cloud → ℝ≥0∞}
    (m : ∀ (α : Type) [MeasurableSpace α] {z : α → Plane} {X : α → Cloud},
      Measurable z → Many X → Measurable fun a => f (z a) (X a)) :
    (∫⁻ z in A, integrate k B (f z)) =
      integrate k B (fun X => ∫⁻ z in A, f z X) := by
  have e (z) : Borel (f z) := fun _ _ _ h => m _ measurable_const h
  have d : Borel (fun X => ∫⁻ z in A, f z X) := by
    intro α _ X h
    exact Measurable.lintegral_prod_right' (ν := volume.restrict A)
      (f := fun v : α × Plane => f v.2 (X v.1)) (m _ measurable_snd (h.comp measurable_fst))
  rw [← reference_apply d]
  simp only [← reference_apply (e _) k B]
  exact lintegral_lintegral_swap (f := fun z x => f z (draw x))
    (m _ measurable_fst (draw_many.comp measurable_snd)).aemeasurable

end Orient.Evo.Dyn
