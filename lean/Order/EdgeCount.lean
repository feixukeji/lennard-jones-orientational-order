import Order.LeafScales

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def neighbours (p : Period) (V : Finset Cell) (Q : Cell) :=
  V.filter fun B => sepDist p (ctr p Q) (ctr p B) ≤ 2*(width p Q+width p B)

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

theorem neighbours_card (hx : r.admissible j p X) (m : Q ∈ vertices r j p X) :
    (neighbours p (vertices r j p X) Q).card ≤ 3*31^2 := by
  let N := neighbours p (vertices r j p X) Q
  let I := Finset.Icc (Q.1 - 1) (Q.1 + 1)
  have reg {B : Cell} (b : B ∈ vertices r j p X) : Code.Regular r j p X B :=
    ⟨(Finset.mem_filter.mp b).1, (Finset.mem_filter.mp b).2.1⟩
  have scale {A B : Cell} (s : side (r.a.M j) A ≤ 2 * side (r.a.M j) B) :
      width p A ≤ 2 * width p B := by
    have w := mul_le_mul_of_nonneg_right s (spacing_pos hx).le
    rw [mul_assoc, side_eq hx.1, side_eq hx.1] at w
    exact w
  have level {A B : Cell} (w : width p A ≤ 2 * width p B) : B.1 ≤ A.1 + 1 := by
    rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2), width, width, div_div, ← pow_succ,
      div_le_div_iff_of_pos_left p.pos (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at w
    exact w
  have bounds (B) (h : B ∈ N) :
      B.1 ∈ I ∧ sepDist p (ctr p B) (ctr p Q) < 7 * width p B := by
    obtain ⟨b, near⟩ := Finset.mem_filter.mp h
    have wB := scale (comparable_sides hx (reg b) (reg m).1 near)
    rw [p.sep_symm, add_comm (width p Q)] at near
    have wQ := scale (comparable_sides hx (reg m) (reg b).1 near)
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (level wB), level wQ⟩, ?_⟩
    linarith only [near, wQ, width_pos p B]
  have size : I.card ≤ 3 := by
    unfold I
    rw [Nat.card_Icc]
    omega
  rw [Nat.mul_comm 3]
  refine (Finset.card_le_mul_card_image_of_maps_to (s := N) (t := I) (f := Prod.fst)
    (fun B h => (bounds B h).1) (31^2) ?_).trans (Nat.mul_le_mul_left _ size)
  intro l _
  have sub : N ⊆ leaves r.a (r.a.M j) p (fixed r j p X) :=
    fun _ h => (reg (Finset.mem_filter.mp h).1).1
  refine level_near _ ((Finset.filter_subset _ _).trans sub) (ctr p Q) 7 ?_ (l := l)
    (fun _ h => (Finset.mem_filter.mp h).2)
  intro B h
  simpa using (bounds B (Finset.mem_filter.mp h).1).2

end Orient.Rec.Fibre
