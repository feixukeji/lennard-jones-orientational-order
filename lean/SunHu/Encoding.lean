import SunHu.Reduction
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! §9.2. A Borel encoding of bounded observations in a compact
metrizable space, with an explicit reconstruction on the finite locus. -/
open LJ LJ.Local MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace SunHu.Spec

abbrev Words := ℕ → Bool
def blank : Config := ⟨∅,fun _ => Set.finite_empty.subset inter_subset_left⟩

theorem closed_config (X : Config) : IsClosed X.1 := by
  apply isClosed_iff_frequently.mpr
  intro x h
  have e : ∀ᶠ y in 𝓝 x, y ∈ Metric.closedBall (0:Plane) (‖x‖+1) :=
    Metric.closedBall_mem_nhds_of_mem (by simp)
  exact ((X.2 _).isClosed.mem_of_frequently_of_tendsto
    (f:=id) (h.and_eventually e) tendsto_id).1

theorem coding : ∃ f : Config → Words, Measurable f ∧ Function.Injective f := by
  obtain ⟨B,c,_,basis⟩ := TopologicalSpace.exists_countable_basis Plane
  obtain ⟨y,h,_⟩ := basis.exists_subset_of_mem_open (mem_univ (0:Plane)) isOpen_univ
  obtain ⟨b,e⟩ := c.exists_eq_range ⟨_,h⟩
  rw [e] at basis
  let f := fun (X : Config) i => if X.meas (b i) ≠ 0 then true else false
  have m (i) := basis.isOpen (mem_range_self i)
  have sub (X Y : Config) (t : f X = f Y) : X.1 ⊆ Y.1 := by
    intro x hx
    by_contra v
    obtain ⟨_,⟨i,rfl⟩,a,l⟩ := basis.exists_subset_of_mem_open (show x ∈ Y.1ᶜ from v)
      (closed_config Y).isOpen_compl
    have r := (X.meas_ne_zero_iff _).mpr ⟨_,hx,a⟩
    have u : Y.meas (b i) = 0 := by
      rw [←not_ne_iff,Y.meas_ne_zero_iff]
      rintro ⟨z,hz,k⟩
      exact l k hz
    have p := congrFun t i
    simp [f,r,u] at p
  refine ⟨f,Measurable.of_eval fun i => ?_,fun X Y t =>
    Config.ext' (Set.Subset.antisymm (sub X Y t) (sub Y X t.symm))⟩
  have a : Measurable (fun X : Config => X.meas (b i)) :=
    Config.measurable_meas_set measurable_id (measurable_snd (m i).measurableSet)
  exact Measurable.ite (measurableSet_eq_fun a measurable_const).compl
    measurable_const measurable_const

def encode := coding.choose
theorem encode_meas : Measurable encode := coding.choose_spec.1
theorem encode_inj : Function.Injective encode := coding.choose_spec.2

def ordered (k : ℕ) := {x : Fin k → Plane | StrictMono (embeddingReal Plane ∘ x)}
theorem ordered_meas (k : ℕ) : MeasurableSet (ordered k) := by
  have eq : ordered k = ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i < j),
      {x | embeddingReal Plane (x i) < embeddingReal Plane (x j)} := by
    ext x
    simp only [ordered,mem_ofPred_eq,mem_iInter,StrictMono,Function.comp_apply]
  rw [eq]
  have m := (measurableEmbedding_embeddingReal Plane).measurable
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (m.comp (measurable_pi_apply i))
      (m.comp (measurable_pi_apply j)))

theorem ordered_image (k : ℕ) :
    MeasurableEmbedding (fun x : ordered k => encode (blank.add x.val)) := by
  let := (ordered_meas k).standardBorel
  apply (encode_meas.comp ((add_section blank k).comp measurable_subtype_coe)).measurableEmbedding
  intro x y h
  have e := congrArg (fun X : Config => X.1) (encode_inj h)
  have t : range x.val = range y.val := by simpa [Function.comp,Config.add,blank] using e
  have m : embeddingReal Plane ∘ x.val = embeddingReal Plane ∘ y.val :=
    (StrictMono.range_inj_of_wellFoundedLT x.property y.property).mp (by rw [range_comp,range_comp,t])
  exact Subtype.ext (funext fun i => (measurableEmbedding_embeddingReal Plane).injective
    (congrFun m i))

theorem sorted_rep {X : Config} (h : X.1.Finite) :
    ∃ (k : ℕ) (x : ordered k), blank.add x.val = X := by
  let F := h.toFinset.image (embeddingReal Plane)
  let y := F.orderEmbOfFin rfl
  have m (i) : ∃ x ∈ X.1, embeddingReal Plane x = y i := by
    simpa only [F,Finset.mem_image,h.mem_toFinset] using F.orderEmbOfFin_mem rfl i
  choose x a e using m
  have d : embeddingReal Plane ∘ x = y := funext e
  have q : x ∈ ordered F.card := by
    change StrictMono (embeddingReal Plane ∘ x)
    rw [d]
    exact y.strictMono
  refine ⟨_,⟨x,q⟩,Config.ext' ?_⟩
  suffices range x = X.1 by simpa [Config.add,blank]
  refine Set.Subset.antisymm (range_subset_iff.mpr a) ?_
  intro z hz
  have r : embeddingReal Plane z ∈ range y := by
    rw [show range y = (F:Set ℝ) from F.range_orderEmbOfFin rfl]
    exact Finset.mem_image.mpr ⟨z,h.mem_toFinset.mpr hz,rfl⟩
  obtain ⟨i,hi⟩ := r
  exact ⟨i,(measurableEmbedding_embeddingReal Plane).injective ((e i).trans hi)⟩




def smallCodes (A : Set Config) : Set Words := {y | ∃ X ∈ A, X.1.Finite ∧ encode X = y}

theorem smallCodes_meas {A : Set Config} (h : MeasurableSet A) :
    MeasurableSet (smallCodes A) := by
  let f := fun (k : ℕ) (x : ordered k) => blank.add x.val
  have e : smallCodes A = ⋃ k : ℕ, (encode ∘ f k) '' (f k ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨X,m,c,rfl⟩
      obtain ⟨k,x,rfl⟩ := sorted_rep c
      exact mem_iUnion.mpr ⟨k,x,m,rfl⟩
    · intro m
      obtain ⟨k,x,a,rfl⟩ := mem_iUnion.mp m
      exact ⟨_,a,by simpa [f,blank,Config.add] using finite_range x.val,rfl⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => (ordered_image k).measurableSet_image'
    (((add_section blank k).comp measurable_subtype_coe) h)

def decode (y : Words) : Config :=
  if e : y ∈ smallCodes univ then e.choose else blank

theorem decoded {X : Config} (f : X.1.Finite) : decode (encode X) = X := by
  have h : encode X ∈ smallCodes univ := ⟨X,mem_univ _,f,rfl⟩
  rw [decode,dite_eq_left h]
  exact encode_inj h.choose_spec.2.2

theorem decode_meas : Measurable decode := by
  intro A m
  have e : decode ⁻¹' A = smallCodes A ∪ ((smallCodes univ)ᶜ ∩ (fun _ : Words => blank) ⁻¹' A) := by
    ext y
    by_cases p : y ∈ smallCodes univ
    · rw [mem_preimage,decode,dite_eq_left p]
      simp only [mem_union,mem_inter_iff,mem_compl_iff,p,not_true_eq_false,
        false_and,or_false]
      refine ⟨fun a => ⟨_,a,p.choose_spec.2⟩,?_⟩
      rintro ⟨X,a,_,u⟩
      rwa [encode_inj (p.choose_spec.2.2.trans u.symm)]
    · have b : y ∉ smallCodes A := by
        rintro ⟨X,_,h,e⟩
        exact p ⟨X,mem_univ _,h,e⟩
      simp [p,b,decode]
  rw [e]
  exact (smallCodes_meas m).union ((smallCodes_meas MeasurableSet.univ).compl.inter
    (measurable_const m))

end SunHu.Spec

