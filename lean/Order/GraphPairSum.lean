import Order.GraphLongList

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R T : ℝ} (G : Net b p y l q)

def pairRoots (R : ℝ) (v : Lattice) :=
  univ.filter fun s : G.Sites => ‖pt v‖ ≤ R ∨ G.routed s v

lemma pairs_sum (big : R ≤ T/(2*l)) (a : Params) (n : ℕ) (S : ℕ → Shell b)
    (z : InputVec b) :
    G.pairs false a R (G.farList R T) n S ((flatten b).symm z) =
      ∑ v ∈ offsets (T/(2*l)), (∑ s ∈ G.pairRoots R v, G.pairTerm a s v z) / 12 := by
  have near : offsets R = (offsets (T/(2*l))).filter fun v => ‖pt v‖ ≤ R := by
    ext v
    rw [mem_filter, offsets_iff, offsets_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans big⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have term (v : Lattice) (s : G.Sites) :
      pair a (edge (G.reference false) v s) (G.diff false ((flatten b).symm z) s v) =
        G.pairTerm a s v z := by
    rw [edge, G.reference_zero, sub_zero]
    rfl
  have combined :
      (∑ v ∈ offsets R, ∑ s, G.pairTerm a s v z) +
      (∑ s, ∑ v ∈ G.farList R T s, G.pairTerm a s v z) =
      ∑ v ∈ offsets (T/(2*l)), ∑ s ∈ G.pairRoots R v, G.pairTerm a s v z := by
    rw [near]
    simp only [farList, pairRoots, sum_filter]
    rw [sum_comm (s := (univ : Finset G.Sites)), ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : ‖pt v‖ ≤ R
    · simp [h, not_lt.mpr h]
    simp [h, lt_of_not_ge h]
  simp only [pairs, Bool.false_eq_true, ↓reduceIte, add_zero, routedPairs, short, long, term]
  rw [← add_div, ← add_div, combined, ← sum_div, div_div, show (2:ℝ)*6 = 12 by norm_num]

end Orient.Vib.Pinned.Net
