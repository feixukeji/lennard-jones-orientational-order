import Order.NetLabels
import Order.GraphForms

/-! Counting directed pairs. Each choice of first spoke contributes a
sixth of a directed term. Terms with two fixed endpoints vanish. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R t : ℝ}

abbrev Bond (b : Record) := b.Label × b.Label
abbrev Copies (b : Record) := b.Label → b.Label → Lattice

def mobile (e : Bond b) :=
  (∃ i, e.1 = Sum.inr i) ∨ (∃ i, e.2 = Sum.inr i)

def vectorAt (p : Period) (b : Record) (y : b.Space) (v : Copies b) (e : Bond b) :=
  b.pos y e.2 - b.pos y e.1 + p.shift (v e.1 e.2)

def bonds (p : Period) (b : Record) (y : b.Space) (v : Copies b) (t : ℝ) :=
  univ.filter fun e : Bond b => e.1 ≠ e.2 ∧ mobile e ∧ ‖vectorAt p b y v e‖ < 2*t

def term (a : Params) (p : Period) (b : Record) (y : b.Space) (v : Copies b)
    (u : b.Space) (e : Bond b) :=
  pair a (vectorAt p b y v e) (jump b e.1 e.2 u)

def selected (a : Params) (p : Period) (b : Record) (y : b.Space) (v : Copies b) (t : ℝ)
    (u : b.Space) := (∑ e ∈ bonds p b y v t, term a p b y v u e)/2

namespace Net
variable (G : Net b p y l q)

def farList (R t : ℝ) (i : G.Sites) :=
  (offsets (t/(2*l))).filter fun v => R < ‖pt v‖ ∧ G.routed i v

lemma far_cut (R t : ℝ) : G.cutLists R (G.farList R t) :=
  fun _ _ h => (mem_filter.mp h).2

def allList (R t : ℝ) (i : G.Sites) := offsets R ∪ G.farList R t i

abbrev Tag := G.Sites × Lattice

def bondOf (x : G.Tag) : Bond b :=
  (G.label x.1.1, G.label (move G.frame x.2 x.1).1)

def tags (R t : ℝ) : Finset G.Tag :=
  (univ.biUnion fun i : G.Sites => (G.allList R t i).image fun v => (i,v)).filter
    fun x => mobile (G.bondOf x)

lemma tag_iff (x : G.Tag) : x ∈ G.tags R t ↔
    x.2 ∈ G.allList R t x.1 ∧ mobile (G.bondOf x) := by
  rcases x with ⟨s,v⟩
  simp [tags]

def multiplicity (R t : ℝ) (e : Bond b) :=
  ((G.tags R t).filter fun x => G.bondOf x = e).card

def uncovered (R t : ℝ) (e : Bond b) := 1 - (G.multiplicity R t e:ℝ)/6

def missing (v : Copies b) (R t T : ℝ) (k : ℕ) : Shell b where
  pairs := (bonds p b y v t).filter fun e =>
    G.multiplicity R t e < 6 ∧ ‖vectorAt p b y v e‖ ∈ Set.Ico (T*2^k) (2*(T*2^k))
  shift := v
  weight i j := G.uncovered R t (i,j)

lemma true_diff (card : (b.placed p y).card = b.fixed+b.free) (u : b.Space) (x : G.Tag) :
    G.diff true u x.1 x.2 = jump b (G.bondOf x).1 (G.bondOf x).2 u := by
  rw [diff_eq]
  change G.lift u _ - G.lift u _ = _
  rw [G.lift_value card,G.lift_value card]
  rfl

lemma active_iff (card : (b.placed p y).card = b.fixed+b.free)
    (i : Fin G.ext.layout.free) :
    (∃ j, G.label i = Sum.inr j) ↔ i ∈ G.ext.active := by
  constructor
  · rintro ⟨j,h⟩
    rw [G.label_injective (h.trans (G.label_map card j).symm)]
    exact mem_image_of_mem _ (mem_univ j)
  rintro m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  exact ⟨j,G.label_map card j⟩

end Net
end Orient.Vib.Pinned
