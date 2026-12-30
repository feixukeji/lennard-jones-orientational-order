import SunHu.EvoChain
import SunHu.Specification

/-! Counts of edits in finite windows and marked projections. -/
open LJ LJ.Local MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Evo

def oneWay (W : Window) (X Y : Config) := W.points X \ W.points Y
def changes (W : Window) (X Y : Config) := oneWay W X Y ∪ oneWay W Y X

theorem change_mem (W : Window) (X Y : Config) (x : Plane) :
    x ∈ changes W X Y ↔ x ∈ W.carrier ∧ ¬(x ∈ X.1 ↔ x ∈ Y.1) := by
  simp only [changes,oneWay,mem_union,mem_sdiff,Window.mem_points]
  tauto

theorem present : MeasurableSet {p : Config × Plane | p.2 ∈ p.1.1} := by
  have f : Measurable (fun a : Config × Plane => a.1.meas {a.2}) :=
    Config.measurable_meas_set measurable_fst
      (B:=fun a : Config × Plane => {a.2})
      (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
  have e (a : Config × Plane) : a.1.meas {a.2} ≠ 0 ↔ a.2 ∈ a.1.1 := by
    rw [Config.meas_ne_zero_iff]
    simp
  simpa only [← e] using
    (show MeasurableSet {a : Config × Plane | a.1.meas {a.2} ≠ 0} from
      (measurableSet_eq_fun f measurable_const).compl)

theorem oneway_meas (W : Window) :
    Measurable (fun z : Config × Config => ((oneWay W z.1 z.2).card:ℝ)) := by
  let F := fun (z : Config × Config) (x : Plane) => if x ∈ z.2.1 then (0:ℝ) else 1
  have f : Measurable (Function.uncurry F) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact ((measurable_snd.comp measurable_fst).prodMk measurable_snd) present
  have e (z : Config × Config) :
      ((oneWay W z.1 z.2).card:ℝ) = ∑ x ∈ W.points z.1, F z x := by
    have k : oneWay W z.1 z.2 = (W.points z.1).filter (fun x => x ∉ z.2.1) := by
      ext x
      simp only [oneWay,mem_sdiff,mem_filter,Window.mem_points]
      tauto
    rw [k,←sum_boole]
    exact sum_congr rfl (fun x _ => by simp [F])
  simp_rw [e]
  exact Cutoff.rsum _ measurable_fst f

theorem changes_meas (W : Window) :
    Measurable (fun z : Config × Config => ((changes W z.1 z.2).card:ℝ)) := by
  have e (X Y : Config) : (changes W X Y).card =
      (oneWay W X Y).card+(oneWay W Y X).card := by
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  simp_rw [e,Nat.cast_add]
  have f := (oneway_meas W).add ((oneway_meas W).comp measurable_swap)
  simpa only [Pi.add_def,Function.comp_def,Prod.fst_swap,Prod.snd_swap] using f

def editCost (W : Window) : Cost Config where
  d X Y := ENNReal.ofReal (changes W X Y).card
  measurable := (changes_meas W).ennreal_ofReal
  refl X := by simp [changes,oneWay]
  triangle X Y Z := by
    have k : changes W X Z ⊆ changes W X Y ∪ changes W Y Z := by
      intro t ht
      simp only [change_mem,mem_union] at *
      tauto
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast ((card_le_card k).trans (card_union_le _ _))

theorem measure_count (W : Window) (X Y : Config) :
    (editCost W).d X Y = ((changes W X Y).card:ℝ≥0∞) :=
  ENNReal.ofReal_natCast _

namespace Cloud
variable {E : Type} [MeasurableSpace E] [DecidableEq E]

def locations (v : E → Plane) (x : Cloud E) : Config :=
  ⟨(x.pts.image v : Set Plane),fun _ => (x.pts.image v).finite_toSet.subset Set.inter_subset_left⟩

omit [MeasurableSpace E] [DecidableEq E] in
theorem loc_mem (v : E → Plane) (x : Cloud E) (z : Plane) :
    z ∈ (locations v x).1 ↔ ∃ e ∈ x.pts, v e = z := by
  simp [locations]

theorem loc_meas {v : E → Plane} (m : Measurable v) : Measurable (locations v) := by
  apply from_labels
  intro I i
  let Y : Config := ⟨∅,fun _ => by simp⟩
  let e := Fintype.equivFin I
  let T (x : I → E) (j) := v (x (e.symm j))
  have k (x) : locations v (pack x) = Y.add (T x) := by
    apply Config.ext'
    ext z
    simp only [loc_mem,pack,Unordered.atoms,mem_image,mem_univ,true_and,Config.add,
      Set.mem_union,Set.mem_range,Y,Set.notMem_empty,or_false,T]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨e j,by simp⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨e.symm j,rfl⟩,rfl⟩
  simp_rw [k]
  exact (Spec.add_section Y _).comp
    (show Measurable T from Measurable.of_eval fun j => m.comp (measurable_pi_apply _))

omit [MeasurableSpace E] in
theorem replace (v : E → Plane) (W : Window) (c a d : Cloud E) :
    (editCost W).d (locations v (join c a)) (locations v (join c d)) ≤
      ENNReal.ofReal ((a.pts.card:ℝ)+d.pts.card) := by
  have e : changes W (locations v (join c a)) (locations v (join c d)) ⊆
      a.pts.image v ∪ d.pts.image v := by
    intro z hz
    simp only [change_mem,loc_mem,join,mem_union,mem_image] at hz ⊢
    grind
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast (card_le_card e).trans ((card_union_le _ _).trans
    (add_le_add card_image_le card_image_le))

end Cloud
end SunHu.Evo

