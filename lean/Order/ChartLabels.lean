import Order.GridMotion

/-! Recover all identifications from the motions of adjacent cells.
When one of the cells is small, the other is at most twice the cutoff. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q B : Cell}
  {i k : Lattice} {x y x' y' : Plane}

lemma candidate_near (R : Ready r j) (hx : r.admissible j p X)
    (pr : Predictions r j p X) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (q : Q ∈ tiles r j p X) (m : (i,x) ∈ candidates r j p X Q) :
    sepDist p (ctr p Q) (p.wrap x) ≤ 2*width p Q := by
  rw [p.sep_symm,← p.wrap_eq (centre_domain q),p.sep_wrap]
  refine (p.sep_le_norm _ _).trans ?_
  rcases lt_or_ge (side (r.a.M j) Q) (Code.threshold r.a) with t|t
  · exact (small_grid R hx hp t m).2
  have v : Q ∈ vertices r j p X :=
    Finset.mem_filter.mpr ⟨q,t,_,(candidate_index ⟨q,t⟩ m).1⟩
  exact (index_distance hx pr hs v m).trans (by linarith [width_pos p Q])

lemma sized_partner (R : Ready r j) (hx : r.admissible j p X)
    (pr : Predictions r j p X) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (q : Q ∈ tiles r j p X) (b : B ∈ tiles r j p X)
    (a : (i,x) ∈ candidates r j p X Q) (c : (k,y) ∈ candidates r j p X B)
    (eq : p.wrap x = p.wrap y) (s : side (r.a.M j) Q < Code.threshold r.a) :
    side (r.a.M j) B ≤ 2*Code.threshold r.a := by
  rcases lt_or_ge (side (r.a.M j) B) (Code.threshold r.a) with t|t
  · linarith [R.threshold]
  have d := candidate_near R hx pr hp hs q a
  have e := candidate_near R hx pr hp hs b c
  rw [eq] at d
  rw [p.sep_symm] at e
  have w := comparable_sides hx (B := B) ⟨b,t⟩ q
    ((p.sep_triangle _ (p.wrap y) _).trans (by linarith))
  linarith

namespace Paired
variable (h : Paired r j p X Y)
include h

theorem matching (R : Ready r j) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (bonds : bondMove r j p X = bondMove r j p Y)
    (q : Q ∈ Fibre.tiles r j p X) (b : B ∈ Fibre.tiles r j p X)
    (a : (i,x) ∈ candidates r j p X Q) (c : (k,y) ∈ candidates r j p X B)
    (a' : (i,x') ∈ candidates r j p Y Q) (c' : (k,y') ∈ candidates r j p Y B)
    (eq : p.wrap x = p.wrap y) : p.wrap x' = p.wrap y' := by
  rcases lt_or_ge (side (r.a.M j) Q) (Code.threshold r.a) with s|s
  · exact h.short_match R hp q b (by linarith [R.threshold])
      (sized_partner R h.1 h.2.2.1 hp hs q b a c eq s) a c a' c' eq
  rcases lt_or_ge (side (r.a.M j) B) (Code.threshold r.a) with t|t
  · exact h.short_match R hp q b (sized_partner R h.1 h.2.2.1 hp hs b q c a eq.symm t)
      (by linarith [R.threshold]) a c a' c' eq
  have mq : Q ∈ vertices r j p X :=
    Finset.mem_filter.mpr ⟨q,s,_,(candidate_index ⟨q,s⟩ a).1⟩
  have mb : B ∈ vertices r j p X :=
    Finset.mem_filter.mpr ⟨b,t,_,(candidate_index ⟨b,t⟩ c).1⟩
  obtain ⟨z,u,v,m,n,_⟩ := contact_positions q b (candidate_contact h.1 h.2.2.1 hs mq mb a c eq)
  apply h.regular_match R hs mq mb a c a' c' eq
  have f := h.corner R hp hs bonds z u v
  dsimp only [tileAt] at f
  rwa [owner_eq R.factor q m,owner_eq R.factor b n] at f

lemma transfer_match (R : Ready r j) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (bonds : bondMove r j p X = bondMove r j p Y) {i k : ℕ}
    (m : identified p (entries r j p X) i k) : identified p (entries r j p Y) i k := by
  obtain ⟨x,y,a,b,e⟩ := m
  obtain ⟨Q,m,u⟩ := Finset.mem_biUnion.mp a
  obtain ⟨B,n,v⟩ := Finset.mem_biUnion.mp b
  obtain ⟨⟨i,x⟩,c,g⟩ := Finset.mem_image.mp u
  obtain ⟨⟨k,y⟩,d,f⟩ := Finset.mem_image.mp v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
  obtain ⟨x',c'⟩ := h.copy R hs m c
  obtain ⟨y',d'⟩ := h.copy R hs n d
  exact ⟨x',y',entry_candidate.mpr ⟨h.leaves_eq ▸ m,c'⟩,entry_candidate.mpr ⟨h.leaves_eq ▸ n,d'⟩,
    h.matching R hp hs bonds m n c d c' d' e⟩

theorem label_eq (R : Ready r j) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (ox : AtlasOK r j p X) (oy : AtlasOK r j p Y)
    (bonds : bondMove r j p X = bondMove r j p Y) : labelSet r j p X = labelSet r j p Y :=
  labels_of_matches ox oy (entryIds_eq R h.1 h.2.1 h.2.2.1 h.2.2.2.1 hs h.2.2.2.2)
    fun _ _ => ⟨h.transfer_match R hp hs bonds,h.rev.transfer_match R hp hs bonds.symm⟩

end Paired
end Orient.Rec.Fibre
