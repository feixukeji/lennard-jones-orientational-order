import Order.GridScale
import Order.TreeRadius

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B : Cell} {z : Plane}

open LJ.Local in
private lemma label_hex_bound (i : Lattice) : (hex i : ℝ) ≤ 2 * ‖triPoint 1 i‖ := by
  have h := hd_le_norm_ev i
  unfold ev at h
  rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at h
  have b : Real.sqrt 3 / 2 * hd i ≤ ‖triPoint 1 i‖ := by
    apply le_of_mul_le_mul_left _ aLJ_pos
    linarith only [h]
  have hs : 1 ≤ Real.sqrt 3 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by positivity)
  rw [show hex i = hd i by unfold hex rad hd; rw [max_assoc]]
  linarith only [b, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (hd i))]

private lemma translation_hex {t : Move} {i k : Lattice} (h : act t i = k) :
    hex t.2 ≤ hex k + hex i := by
  have neg (w : Lattice) : hex (-w) = hex w := by
    simp only [hex, rad, Prod.fst_neg, Prod.snd_neg, ← neg_add, Int.natAbs_neg]
  have e : t.2 = k - turn t.1 false i := eq_sub_iff_add_eq.mpr h
  rw [e, sub_eq_add_neg]
  exact (hex_add _ _).trans_eq (by rw [neg, turn_hex])

theorem move_size (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (u : meets p Q z) (v : meets p B z) :
    (move r j p X Q B).2 ∈ Concrete.box
      (100*((vertices r j p X).card+1)*r.a.M j) := by
  let N := ((vertices r j p X).card + 1) * r.a.M j
  suffices bound : hex (move r j p X Q B).2 ≤ 100 * N by
    rw [Nat.mul_assoc]
    exact (Finset.mem_filter.mp (in_ball.mpr bound)).1
  by_cases both : Q ∈ vertices r j p X ∧ B ∈ vertices r j p X
  swap
  · rw [move, dite_eq_right (fun h => both ⟨h.1, h.2.1⟩)]
    exact Nat.zero_le _
  obtain ⟨q, b⟩ := both
  obtain ⟨x, mx, _, _, d, _⟩ := vertex_star R hx pr q u
  have label {A : Cell} (a : A ∈ vertices r j p X) (w : meets p A z) :
      hex (liftLabel r j p X A x) ≤ 40 * N := by
    have local_mem := inner_local (meet_near R hx a w d) (lift_support mx _)
    have radius := chart_radius hx pr hs a local_mem
    apply (Nat.cast_le (α := ℝ)).mp
    unfold liftLabel N
    push_cast
    refine (label_hex_bound _).trans ?_
    linarith only [radius]
  refine (translation_hex (move_test R hx pr q b u v mx d)).trans ?_
  have total := Nat.add_le_add (label b v) (label q u)
  rw [← Nat.add_mul] at total
  exact total.trans (Nat.mul_le_mul_right N (by decide))

end Orient.Rec.Fibre
