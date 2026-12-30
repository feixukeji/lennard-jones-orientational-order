import Order.GuardSums
import Order.JointPairTaylor

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R T : ℝ}
    (G : Net b p y l q)

def movedPair (a : Params) (θ : G.Angles) (s : G.Sites) (v : Lattice) (x : InputVec b) :=
  pair a (triPoint l v + G.chartError θ s v) (G.movedRead θ s x v)

lemma moved_pair_eq (a : Params) (θ : G.Angles) (s : G.Sites) (v : Lattice) (x : InputVec b) :
    G.movedPair a θ s v x = pair a (edge (G.reference true) v s)
      (G.diff true (axesBack (G.toFrames θ) x) s v) := by
  rw [movedPair, chartError, Pi.sub_apply, add_sub_cancel, G.moved_read,
    edge, G.reference_zero, sub_zero]
  simp only [Function.comp_apply, reference, ↓reduceIte, pair, ← map_smul, ← map_add,
    LinearIsometryEquiv.norm_map]

lemma routed_sum (big : R ≤ T/(2*l)) (a : Params) (θ : G.Angles) (x : InputVec b) :
    G.routedPairs true a R (G.farList R T) (axesBack (G.toFrames θ) x) =
      ∑ v ∈ offsets (T/(2*l)), (∑ s ∈ G.pairRoots R v, G.movedPair a θ s v x) / 12 := by
  have near : offsets R = (offsets (T/(2*l))).filter fun v => ‖pt v‖ ≤ R := by
    ext v
    rw [mem_filter, offsets_iff, offsets_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans big⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [routedPairs, short, long, ← add_div, ← add_div, div_div,
    show (2:ℝ)*6 = 12 by norm_num, ← sum_div]
  apply congrArg (fun z : ℝ => z / 12)
  rw [near]
  simp only [farList, pairRoots, sum_filter, G.moved_pair_eq]
  rw [sum_comm (s := (univ : Finset G.Sites)), ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : ‖pt v‖ ≤ R
  · simp [h, not_lt.mpr h]
  simp [h, lt_of_not_ge h]

end Orient.Vib.Pinned.Net
