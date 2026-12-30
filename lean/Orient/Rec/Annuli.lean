import Orient.Rec.Nets

noncomputable section
open Set LJ
open scoped Classical
namespace Orient.Rec

/-! Radii here are in units of the net spacing Rᵢ ℓ / 1024. In particular
the inner and outer radii are Rᵢ ℓ / 256 and 128 Rᵢ ℓ respectively. -/
def band (p : Period) (d : ℝ) (x : Plane) : Set Plane :=
  {z | 4*d ≤ sepDist p x z ∧ sepDist p x z ≤ 131072*d}

def centres (p : Period) (d : ℕ → ℝ) (N : ℕ → Finset Plane) (i : ℕ) :=
  isolated p (524288*d i) (N i)

def iso (p : Period) (d : ℕ → ℝ) (N : ℕ → Finset Plane) (j : ℕ) :=
  ∑ i ∈ Finset.range j, (centres p d N i).card

variable {p : Period} {P N : ℕ → Finset Plane} {d : ℕ → ℝ}

structure Hierarchy (p : Period) (d : ℕ → ℝ) (P N : ℕ → Finset Plane) : Prop where
  net : ∀ i, Net p (d i) (P i) (N i)
  mono : Monotone P
  pos : ∀ i, 0 < d i
  grow : ∀ i, 2097152*d i ≤ d (i+1)

namespace Hierarchy
variable (h : Hierarchy p d P N)
include h

lemma scales {i j : ℕ} (e : i < j) : 2097152*d i ≤ d j := by
  have m : Monotone d := monotone_nat_of_le_succ fun l => by linarith [h.pos l,h.grow l]
  exact (h.grow i).trans (m e)

lemma count (j : ℕ) : (∑ i ∈ Finset.range (j+1), (N i).card) + (N j).card ≤
    2*(P j).card + iso p d N j :=
  net_sum (A := fun i => 524288*d i) h.net h.mono
    (fun i => by linarith [h.pos i]) (fun i => by linarith [h.pos i,h.grow i]) j

lemma avoid {i : ℕ} {x y : Plane} (hx : x ∈ centres p d N i) (hy : y ∈ P i) :
    sepDist p x y ≤ d i ∨ 524287*d i < sepDist p x y := by
  obtain ⟨z,hz,he⟩ := (h.net i).cover _ hy
  by_cases t : x = z
  · left; rw [t,p.sep_symm]; exact he
  right
  have a := (Finset.mem_filter.mp hx).2 z hz t
  linarith [p.sep_triangle x y z]

lemma no_active {i : ℕ} {x y : Plane} (hx : x ∈ centres p d N i) (hy : y ∈ P i) :
    y ∉ band p (d i) x := by
  rintro ⟨a,b⟩
  rcases h.avoid hx hy with e|e <;> linarith [h.pos i]

lemma earlier {i k : ℕ} {x y : Plane} (hi : i < k)
    (hx : x ∈ centres p d N i) (hy : y ∈ centres p d N k) :
    Disjoint (band p (d i) x) (band p (d k) y) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_,a⟩ ⟨b,c⟩
  have he := h.scales hi
  have t : x ∈ P k := h.mono hi.le ((h.net i).sub (Finset.mem_filter.mp hx).1)
  rcases h.avoid hy t with g|g
  · linarith [h.pos i,p.sep_triangle y x z]
  rw [p.sep_symm x z] at a
  linarith [h.pos i,p.sep_triangle y z x]

lemma disjoint {i k : ℕ} {x y : Plane} (hx : x ∈ centres p d N i) (hy : y ∈ centres p d N k)
    (ne : (i,x) ≠ (k,y)) : Disjoint (band p (d i) x) (band p (d k) y) := by
  rcases lt_trichotomy i k with e|e|e
  · exact h.earlier e hx hy
  · subst k
    apply Set.disjoint_left.mpr
    rintro z ⟨_,a⟩ ⟨_,b⟩
    have g := (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1
      (fun he => ne (by rw [he]))
    rw [p.sep_symm] at b
    linarith [p.sep_triangle x z y,h.pos i]
  exact (h.earlier e hy hx).symm

lemma delayed (j : ℕ) (S : Finset Plane) :
    (∑ i ∈ Finset.range j,
      ((centres p d N i).filter fun x => ∃ y ∈ S, y ∈ band p (d i) x).card) ≤ S.card := by
  let F (i) := (centres p d N i).filter fun x => ∃ y ∈ S, y ∈ band p (d i) x
  let U := (Finset.range j).sigma F
  have m (a : Σ _ : ℕ, Plane) (ha : a ∈ U) :
      a.2 ∈ centres p d N a.1 ∧ ∃ y ∈ S, y ∈ band p (d a.1) a.2 :=
    Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2
  choose! f hf hb using fun a ha => (m a ha).2
  change (∑ i ∈ Finset.range j, (F i).card) ≤ S.card
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn f (fun a ha => hf a ha) ?_
  rintro ⟨i,x⟩ ha ⟨k,y⟩ hc eq
  by_contra ne
  have e : (i,x) ≠ (k,y) := by
    intro t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    exact ne rfl
  exact Set.disjoint_left.mp (h.disjoint (m _ ha).1 (m _ hc).1 e) (hb _ ha)
    (eq.symm ▸ hb _ hc)

end Hierarchy
end Orient.Rec
