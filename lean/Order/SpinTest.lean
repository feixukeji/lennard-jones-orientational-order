import Order.WideTile

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q r : ℝ} (G : Net b p y l q)
    {s : G.Sites} {N : ℕ}

lemma shift_agrees (θ : G.Angles) (s : G.Sites) (v : Lattice) (x z : InputVec b)
    (eq : G.lift ((flatten b).symm x) (move G.frame v s).1 =
      G.lift ((flatten b).symm z) (move G.frame v s).1) :
    G.shiftRead θ s x v = G.shiftRead θ s z v := by
  simp only [shiftRead,G.misalignment_eq,components,eq]

lemma shift_small (θ : G.Angles) (x : InputVec b)
    (small : ∀ i, ‖(flatten b).symm x i‖ ≤ 2)
    (deep : r ≤ G.distance s) (hr : 0 < r) {v : Lattice} (hv : hex v ≤ N) :
    ‖G.shiftRead θ s x v‖^2 ≤ 16*G.patchBill θ s N/r^2 := by
  let e := move G.frame v s
  have bound : ‖G.lift ((flatten b).symm x) e.1‖ ≤ 2 := by
    by_cases active : e.1 ∈ G.ext.active
    · obtain ⟨i,_,hi⟩ := mem_image.mp active
      rw [← hi,G.at_map]
      exact small i
    rw [G.at_pin _ _ active,norm_zero]
    norm_num
  have turn : r^2 * G.siteTurn θ s e ^ 2 ≤ G.patchBill θ s N := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (G.patch_twist θ s hv)
    exact pow_le_pow_left₀ hr.le (deep.trans (le_add_of_nonneg_left zero_le_one)) 2
  refine (G.misalignment_sq θ s v x).trans ?_
  calc
    _ ≤ 4*G.siteTurn θ s e ^ 2 * 2^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (sq_pos_of_pos hr)]
      linarith only [turn]

end Orient.Vib.Pinned.Net
