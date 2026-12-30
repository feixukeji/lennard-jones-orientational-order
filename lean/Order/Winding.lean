import Order.ChartLabels
import Order.Bridge

/-! Two directed transitions suffice for all the additional label
identifications on a fixed layout. The two locations depend only on the
layout, never on the actual chart entries. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud}

private lemma locked_move (R : Ready r j) (hx : r.admissible j p X)
    (pr : Predictions r j p X) {Q B : Cell} {z : Plane}
    (u : meets p Q z) (v : meets p B z) (l : locked p (vertices r j p X) Q B) :
    move r j p X Q B = 0 := by
  by_cases q : Q ∈ vertices r j p X
  swap
  · exact move_off (.inl q)
  by_cases b : B ∈ vertices r j p X
  swap
  · exact move_off (.inr b)
  rcases l with rfl|n|n|⟨n,e⟩|⟨n,e⟩
  · exact move_self R hx pr q u
  · exact (n q).elim
  · exact (n b).elim
  · exact move_parent R hx pr q u v n e
  rw [move_reverse R hx pr q b u v,move_parent R hx pr b v u n e]
  simp [back]

def anchors (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  frozenGrid (gridLevel r j) p (tiles r j p X) (vertices r j p X)

lemma frozen_zero (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (e) (m : e ∈ anchors r j p X) : bondMove r j p X e = 0 := by
  obtain ⟨z,a,b⟩ := bond_meets R p X e
  exact locked_move R hx pr a b (Finset.mem_filter.mp m).2

lemma Paired.anchors_eq (h : Paired r j p X Y) : anchors r j p X = anchors r j p Y := by
  unfold anchors Fibre.tiles
  rw [h.leaves_eq,h.vertices_eq]

theorem two_transitions (R : Ready r j) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (p : Period) (Z : Cloud) :
    ∃ s : Finset (Bonds (2^gridLevel r j)), s.card ≤ 2 ∧
      ∀ X Y : Cloud, Paired r j p X Y → layout r j p X = layout r j p Z →
      AtlasOK r j p X → AtlasOK r j p Y →
      (∀ e ∈ s, bondMove r j p X e = bondMove r j p Y e) →
        labelSet r j p X = labelSet r j p Y := by
  have tree : Determines (anchors r j p Z) :=
    tree_spans R.factor (Finset.filter_subset _ _)
  obtain ⟨s,c,t⟩ := dual_torus tree
  refine ⟨s,c,?_⟩
  intro X Y h l ox oy m
  have a : anchors r j p X = anchors r j p Z := by
    unfold anchors tiles
    rw [(Prod.mk.inj (Prod.mk.inj l).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj l).2).2).1]
  refine h.label_eq R hp hs ox oy (t _ _ (h.rule R hp hs) ?_ m)
  intro e he
  have u : e ∈ anchors r j p X := a.symm ▸ he
  rw [frozen_zero R h.1 h.2.2.1 _ u,frozen_zero R h.2.1 h.2.2.2.1 _ (h.anchors_eq ▸ u)]

end Orient.Rec.Fibre
