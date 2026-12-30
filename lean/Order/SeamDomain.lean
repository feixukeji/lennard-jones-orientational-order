import Order.SeamSupport
import Order.SeamMasks

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical ENNReal
namespace Orient.Swap.End
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}

theorem Context.seam_layout (c : Context a U j p q ν) (ref : referenceSeam (run a U) j p q ν)
    (he : e ∈ (run a U).seams j p ν) :
    Layout (pieces (run a U) j p q ν e) (seamPeriod p q e) (centre (a.R j) p ν)
      a.η (width a j) (length (run a U) j) := by
  suffices h : separated (seamPeriod p q e) a.η (seamCloud ν e) ∧
      ∀ x ∈ seamCloud ν e, x.1 ∈ (seamPeriod p q e).domain from c.layout he h.1 h.2
  cases ht : e.periodic <;> simp only [seamPeriod,seamCloud,ht,Bool.false_eq_true,↓reduceIte]
  · obtain ⟨sep,_,inside,ext⟩ := prescribed he ht
    refine ⟨sep,fun x hx => ?_⟩
    rcases Finset.mem_union.mp hx with m|m
    · exact (ext x m).1
    exact (inside x m).1
  obtain ⟨sep,dom,_⟩ := ref e he ht
  exact ⟨sep,dom⟩

theorem prescribed_parts (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) (ht : e.periodic = false) :
    let s := pieces (run a U) j p q ν e
    s.base = e.physical ∧ s.F = ν.2.1 := by
  have empty (R : ℕ) : beyond R false = ∅ := by simp [beyond,bandSet]
  constructor
  · simp only [Parts.base,pieces,physical_eq ref ha he,labels_union,ht,empty,Finset.union_empty,
      sites_union,down_union,show (run a U).a = a from rfl]
    ac_rfl
  simp [pieces,last,ht,empty,sites,down,Run.move]

lemma down_up {p : Period} (z : Plane) {X : Cloud} (dom : ∀ x ∈ X, x.1 ∈ p.domain) :
    down p (up p z X) = X := by
  exact Swap.down_up (z := z) dom

theorem layout_count {s : Parts} {b : Period} {z : Plane} {η d L : ℝ}
    (h : Layout s b z η d L) :
    let lift := fun X => ((up b z X).card:ℝ)
    (s.whole.card:ℝ) = lift s.ann + (lift (s.D ∪ s.I)-lift s.I) +
      (((s.O ∪ s.F).card:ℝ)-lift s.O) := by
  intro lift
  have card (X : Cloud) (sub : X ⊆ s.whole) : lift X = (X.card:ℝ) := by
    have dom : ∀ x ∈ X, x.1 ∈ b.domain := fun x m => h.dom x (sub m)
    exact congrArg Nat.cast (Finset.card_image_of_injOn (up_inj (z := z) dom))
  have ann : s.ann ⊆ s.whole := by
    rw [← s.base_union]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have inner : s.D ∪ s.I ⊆ s.whole := Finset.union_subset Finset.subset_union_left
    (Finset.subset_union_left.trans Finset.subset_union_right)
  rw [card _ ann,card _ inner,card s.I (Finset.subset_union_right.trans inner),
    card s.O (Finset.subset_union_right.trans ann)]
  obtain ⟨d,i,m,o⟩ := h.apart
  have di := (Finset.disjoint_union_right.mp d).1
  have im := (Finset.disjoint_union_right.mp i).1
  have io := (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp i).2).1
  have mo := (Finset.disjoint_union_right.mp m).1
  have imo := Finset.disjoint_union_left.mpr ⟨io,mo⟩
  rw [Parts.whole,Parts.ann,Finset.card_union_of_disjoint d,Finset.card_union_of_disjoint i,
    Finset.card_union_of_disjoint m,Finset.card_union_of_disjoint o,
    Finset.card_union_of_disjoint imo,Finset.card_union_of_disjoint im,
    Finset.card_union_of_disjoint di]
  push_cast
  ring

end Orient.Swap.End
