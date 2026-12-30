import Order.FlowChart
import Order.FlowMass
import Order.FlowFaceDefs

/-! One finite index set is used on all faces of the deletion cube.
Every index consists of the erased cloud and the boundary labels. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin SectorSpace

variable {r : Run} {j k : ℕ} {p : Period} {C D X Y : Cloud} {u : Map} {t K : ℝ}
  {x y : Args k} {σ : Fin k → Bits} {i : Index}

lemma move_diff (h : Ready p X u) (sub : D ⊆ X) :
    Run.move p u (X \ D) = Run.move p u X \ Run.move p u D :=
  Finset.image_sdiff_of_injOn h.pairs sub

def movedIndex (r : Run) (j : ℕ) (p : Period) (u : Map) (i : Index) : Index :=
  (Run.move p u i.1,relabel r j p i.2 u)

lemma index_image (r : Run) (j : ℕ) (h : Ready p X u) :
    (indices r j X).image (movedIndex r j p u) = indices r j (Run.move p u X) := by
  ext i
  rw [Finset.mem_image,mem_indices]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨sub,f⟩ := mem_indices.mp hq
    refine ⟨Finset.image_mono _ sub,?_⟩
    change relabel r j p q.2 u ∈ r.labels j (Run.move p u X \ Run.move p u q.1)
    rw [← move_diff h sub]
    exact label_ready (h.sub Finset.sdiff_subset) ⟨_,f⟩
  rintro ⟨sub,lab⟩
  have m := Finset.mem_powerset.mpr sub
  rw [Run.move,Finset.powerset_image] at m
  obtain ⟨D,hd,e⟩ := Finset.mem_image.mp m
  change Run.move p u D = i.1 at e
  have le := Finset.mem_powerset.mp hd
  rw [← e,← move_diff h le] at lab
  obtain ⟨E,he⟩ := move_labels (r := r) (j := j) (h.sub (C := X \ D) Finset.sdiff_subset)
  let g := E.symm ⟨i.2,lab⟩
  refine ⟨(D,g.val),mem_indices.mpr ⟨le,g.property⟩,Prod.ext e ?_⟩
  exact (he g).symm.trans (congrArg Subtype.val (E.apply_symm_apply _))

lemma index_inj (r : Run) (j : ℕ) (h : Ready p X u) :
    InjOn (movedIndex r j p u) ↑(indices r j X) := by
  rintro ⟨D,f⟩ ha ⟨B,g⟩ hb e
  obtain ⟨a,hf⟩ := mem_indices.mp ha
  obtain ⟨b,hg⟩ := mem_indices.mp hb
  have ed : D = B := Finset.image_injOn_powerset_of_injOn h.pairs
    (Finset.mem_powerset.mpr a) (Finset.mem_powerset.mpr b) (congrArg Prod.fst e)
  subst B
  obtain ⟨E,he⟩ := move_labels (r := r) (j := j) (h.sub (C := X \ D) Finset.sdiff_subset)
  have eq : E ⟨f,hf⟩ = E ⟨g,hg⟩ := Subtype.ext
    ((he ⟨f,hf⟩).trans ((congrArg Prod.snd e).trans (he ⟨g,hg⟩).symm))
  exact Prod.ext rfl (congrArg Subtype.val (E.injective eq))

def entry (r : Run) (j : ℕ) (p : Period) (t : ℝ) (Y : Cloud) (i : Index)
    (a : ChangeSample r j) : Fun :=
  if fits r j Y i then Action.motion r j p (integrand r j p t) (Y \ i.1) i.1 i.2 a
  else fun _ => 0

lemma entry_eq (h : Ready p Y u) (fit : fits r j Y i) (t : ℝ) {z : Plane} (hz : z ∈ p.domain)
    (q : Sample (r.a.topBit j+1)) :
    entry r j p t Y i (z,q) u =
      charge r j p t z (Run.move p u Y) (movedIndex r j p u i) [] (cloud q) := by
  have h' : fits r j (Run.move p u Y) (movedIndex r j p u i) :=
    mem_indices.mp ((index_image r j h) ▸ Finset.mem_image_of_mem (movedIndex r j p u)
      (mem_indices.mpr fit))
  rw [entry,ite_eq_left fit,charge,ite_eq_left h']
  simp only [Action.motion,integrand,ActionMeasure.contribution,movedIndex,Run.partials,ite_eq_left hz,
    Pi.one_apply,mul_one,← move_diff h fit.1]
  rw [show Run.move p u (Y \ i.1) ∪ Run.move p u i.1 = Run.move p u Y by
    rw [← show Run.move p u (Y \ i.1 ∪ i.1) = Run.move p u (Y \ i.1) ∪ Run.move p u i.1
      from Finset.image_union ..,Finset.sdiff_union_of_subset fit.1]]

lemma entry_sum (h : Ready p Y u) (sub : Y ⊆ X) (t : ℝ) {z : Plane} (hz : z ∈ p.domain)
    (q : Sample (r.a.topBit j+1)) :
    (∑ i ∈ indices r j X, entry r j p t Y i (z,q) u) =
      ∑ i ∈ indices r j (Run.move p u Y), charge r j p t z (Run.move p u Y) i [] (cloud q) := by
  rw [← Finset.sum_subset (Mass.indices_mono (r := r) (j := j) sub) (f := fun i => entry r j p t Y i (z,q) u)
    (fun i _ off => by rw [entry,ite_eq_right (mt mem_indices.mpr off)]),
    ← index_image r j h,Finset.sum_image (index_inj r j h)]
  exact Finset.sum_congr rfl fun _ hi => entry_eq h (mem_indices.mp hi) t hz q

def term (r : Run) (j : ℕ) (p : Period) (t : ℝ) {k : ℕ} (x : Args k)
    (σ : Fin k → Bits) (i : Index) (a : ChangeSample r j) : SectorFn k :=
  fun y B => entry r j p t (sites p σ x B) i a (SectorPartials.record p x y)

lemma sites_sub (p : Period) (x : Args k) (σ : Fin k → Bits) (B : Finset (Fin k)) :
    sites p σ x B ⊆ SectorPartials.cloud p σ x := Finset.image_mono _ (Finset.subset_univ _)

lemma sites_ok (hx : x ∈ domain r p k) (col : coloured r j σ) (B : Finset (Fin k)) :
    r.sectorOK j p (sites p σ x B) :=
  Swap.sector_sub (SectorPartials.cloud_valid hx col) (sites_sub ..)

lemma sites_move (inj : Function.Injective (p.wrap ∘ x)) (σ : Fin k → Bits)
    (y : Args k) (B : Finset (Fin k)) :
    Run.move p (SectorPartials.record p x y) (sites p σ x B) = sites p σ y B := by
  rw [Run.move,sites,Finset.image_image,sites]
  exact Finset.image_congr fun i _ => Prod.ext (record_wrap inj y i) rfl

lemma term_data (η : 0 < r.a.η) (hx : x ∈ domain r p k) (col : coloured r j σ)
    (nn : 0 ≤ K) (terms : Action.Average.Terms r j p (integrand r j p t) K) (i : Index)
    (hy : y ∈ domain r p k) (B : Finset (Fin k)) :
    Measurable (fun a => term r j p t x σ i a y B) ∧
      ∀ a, SectorPartials.Data K y 7 (fun v => term r j p t x σ i a v B) := by
  let Y := sites p σ x B
  by_cases fit : fits r j Y i
  · have sub : Y \ i.1 ∪ i.1 ⊆ SectorPartials.cloud p σ x := by
      rw [Finset.sdiff_union_of_subset fit.1]
      exact sites_sub ..
    let f : r.labels j (Y \ i.1) := ⟨_,fit.2⟩
    simp only [term,entry,show sites p σ x B = Y from rfl,ite_eq_left fit]
    exact ⟨motion_meas η hx hy col sub Finset.sdiff_disjoint f terms,
      fun a => motion_data η hx hy col sub Finset.sdiff_disjoint f terms a⟩
  simp only [term,entry,show sites p σ x B = Y from rfl,ite_eq_right fit]
  refine ⟨measurable_const,fun _ => SectorPartials.of_bound contDiffAt_const ?_⟩
  intro n _
  cases n with
  | zero => simpa using nn
  | succ m => simpa using nn

end Orient.Evo.Flow
