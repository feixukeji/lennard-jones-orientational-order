import Orient.Rec.Fibre.Entries

/-! Track a point represented in more than one leaf. The first occurrence
determines the lift, and all occurrences give the very same displacement. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X Y : Cloud} {b : Record} {z : b.Space}

def freeSet (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (X.image Prod.fst \ fixed r j p X).image (first p (entries r j p X))

def Tracks (r : Run) (j : ℕ) (p : Period) (X : Cloud) (b : Record) :=
  ∃ h : (freeSet r j p X).card = b.free, ∀ i : Fin b.free,
    let n := (freeSet r j p X).orderEmbOfFin h i
    (n,b.lift i) ∈ entries r j p X ∧ first p (entries r j p X) (p.wrap (b.lift i)) = n

lemma track_lookup {A : Finset (ℕ × Plane)} {S K : Finset Plane} (h : Covers p A S) (a : UniqueLift A)
    {n : ℕ} (m : n ∈ (S \ K).image (first p A)) :
    (n,lookup A n) ∈ A ∧ first p A (p.wrap (lookup A n)) = n := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
  have w := (Finset.mem_sdiff.mp hu).1
  obtain ⟨x,hx,_⟩ := first_spec h w
  have e : ∃ y, (first p A u,y) ∈ A := ⟨_,hx⟩
  exact ⟨by rw [lookup,dite_eq_left e]; exact e.choose_spec,by rw [lookup_first h a w]⟩

lemma tracks_encode (ax : AtlasOK r j p X) : Tracks r j p X (encode r γ j p X) := by
  exact ⟨rfl,fun i => track_lookup (K := fixed r j p X) ax.1 ax.2
    ((freeSet r j p X).orderEmbOfFin_mem rfl i)⟩

lemma Pair.free (H : Pair r γ j p X Y) : freeSet r j p X = freeSet r j p Y := by
  have m : marks r j p X = marks r j p Y := congrArg (fun t => t.2.1) (Encodable.encode_injective H.sig)
  unfold freeSet
  rw [free_labels H.ox,free_labels H.oy,H.labels,m]

structure Linked (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X Y : Cloud)
    (b : Record) (z : b.Space) : Prop where
  pair : Pair r γ j p X Y
  src : encode r γ j p X = b
  dst : encode r γ j p Y = {b with lift := z}
  close : ∀ i x y, (i,x) ∈ entries r j p X → (i,y) ∈ entries r j p Y → ‖x-y‖ ≤ p.L/10

namespace Linked
variable (L : Linked r γ j p X Y b z)
include L

lemma lifts (i : Fin b.free) :
    first p (entries r j p X) (p.wrap (b.lift i)) =
      first p (entries r j p Y) (p.wrap (z i)) ∧
    p.wrap (z i) ∈ Y.image Prod.fst ∧ ‖b.lift i-z i‖ ≤ p.L/10 := by
  have a := tracks_encode (γ := γ) L.pair.ox
  have c := tracks_encode (γ := γ) L.pair.oy
  rw [L.src] at a
  rw [L.dst] at c
  unfold Tracks at a c
  rw [L.pair.free] at a
  obtain ⟨_,u⟩ := a
  obtain ⟨_,v⟩ := c
  exact ⟨(u i).2.trans (v i).2.symm,entry_mem L.pair.oy (v i).1,L.close _ _ _ (u i).1 (v i).1⟩

lemma label {x : Plane} (m : p.wrap x ∈ X.image Prod.fst) :
    p.wrap (moved p b z x) ∈ Y.image Prod.fst ∧
    first p (entries r j p X) (p.wrap x) = first p (entries r j p Y) (p.wrap (moved p b z x)) ∧
    ‖moved p b z x-x‖ ≤ p.L/10 := by
  unfold moved
  split
  next t =>
    generalize hi : t.choose = i
    have e : p.wrap (b.lift i) = p.wrap x := hi ▸ t.choose_spec
    obtain ⟨u,hu⟩ := (p.wrap_spec x).2
    obtain ⟨w,hw⟩ := (p.wrap_spec (b.lift i)).2
    obtain ⟨l,hl⟩ := (p.wrap_spec (z i)).2
    have eq : p.wrap (x+(z i-b.lift i)) = p.wrap (z i) := by
      have g : x+(z i-b.lift i) = p.wrap (z i)+p.shift (l+u-w) := by
        rw [p.shift_sub,p.shift_add]
        conv_lhs => rw [hu,hl,hw,e]
        abel
      rw [g,p.wrap_shift (p.wrap_spec _).1]
    rw [eq,add_sub_cancel_left,norm_sub_rev,← e]
    exact ⟨(L.lifts i).2.1,(L.lifts i).1,(L.lifts i).2.2⟩
  next t =>
    have a : p.wrap x ∈ fixed r j p X := by
      by_contra hn
      have f : first p (entries r j p X) (p.wrap x) ∈ freeSet r j p X :=
        Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨m,hn⟩)
      have u := tracks_encode (γ := γ) L.pair.ox
      rw [L.src] at u
      obtain ⟨h,c⟩ := u
      rw [← order_image _ h] at f
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp f
      exact t ⟨i,first_inj L.pair.ox.1 L.pair.ox.2 (entry_mem L.pair.ox (c i).1) m
        ((c i).2.trans e)⟩
    have e := equal_details L.pair.sig L.pair.pins a
    exact ⟨fixed_subset (L.pair.pins ▸ a),congrArg Prod.fst e,by rw [sub_self,norm_zero]; linarith [p.pos]⟩

lemma exact_entry {i x} (m : (i,x) ∈ entries r j p X) : (i,moved p b z x) ∈ entries r j p Y := by
  obtain ⟨y,hy,ey⟩ := L.pair.match_entry m
  obtain ⟨hz,e,d⟩ := L.label (entry_mem L.pair.ox m)
  have eq := first_inj L.pair.oy.1 L.pair.oy.2 hz (entry_mem L.pair.oy hy) (e.symm.trans ey)
  have a := close_lifts eq ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    (by linarith [L.close _ _ _ m hy,p.pos]))
  rw [a]; exact hy

lemma candidate {Q v x} (hq : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X))
    (m : (v,x) ∈ candidates r j p X Q) : (v,moved p b z x) ∈ candidates r j p Y Q :=
  (entry_candidate.mp (L.exact_entry (entry_candidate.mpr ⟨hq,m⟩))).2

end Linked
end Orient.Rec.Fibre
