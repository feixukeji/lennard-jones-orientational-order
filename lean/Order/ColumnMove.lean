import Order.FrameWindow

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete

lemma translated_sum {E : Type} [AddCommMonoid E] {n m : ℕ}
    (scale : m ≤ 3*n) {z : Lattice} (hz : hex z ≤ n) (F : Lattice → E)
    (supp : ∀ v, m < hex (v-z) → F v = 0) :
    ∑ i : Grid n, F i.val = ∑ v ∈ ball m, F (z+v) := by
  have inj : Function.Injective (fun v : Lattice => z+v) := fun _ _ e => add_left_cancel e
  have sub : (ball m).image (fun v => z+v) ⊆ ball (5*n) := by
    refine image_subset_iff.mpr fun v hv => Rec.Fibre.in_ball.mpr ?_
    have len := Rec.Fibre.in_ball.mp hv
    exact (Rec.Fibre.hex_add z v).trans (by omega)
  have off (v) (_ : v ∈ ball (5*n)) (out : v ∉ (ball m).image (fun w => z+w)) :
      F v = 0 := by
    apply supp
    exact lt_of_not_ge fun h => out (mem_image.mpr
      ⟨v-z, Rec.Fibre.in_ball.mpr h, add_sub_cancel _ _⟩)
  change (∑ i ∈ (ball (5*n)).attach, F i.val) = _
  rw [sum_attach, ← sum_subset sub off, sum_image inj.injOn]

private lemma weight_off {m : ℕ} {v : Lattice} (h : m < hex v) : weight m v = 0 :=
  max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h.le))

lemma weights_sum {n m : ℕ} (scale : m ≤ 3*n) {z : Lattice} (hz : hex z ≤ n) :
    ∑ i, weights n m z i = ∑ v ∈ ball m, weight m v := by
  simpa only [weights, add_sub_cancel_left] using
    translated_sum scale hz (fun v => weight m (v-z)) (fun _ h => weight_off h)

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

theorem column_move (a : G.Angles) (s : G.Sites)
    (flat : FlatAt G.frame (12*G.width s) s)
    {v : Lattice} (hv : hex v ≤ G.width s) (size : G.width (move G.frame v s) ≤ 3*G.width s) :
    let n := G.width s
    let m := G.width (move G.frame v s)
    G.smoothColumn a (move G.frame v s) =
      FrameAverage.column (FrameAverage.normalize (weights n m v))
        (fun i : Grid n => G.columns a s i.val) := by
  intro n m
  have shifted : (∑ i : Grid n, weights n m v i • G.columns a s i.val) =
      ∑ w ∈ ball m, weight m w • G.columns a (move G.frame v s) w := by
    refine (translated_sum size hv (fun u => weight m (u-v) • G.columns a s u)
      (fun _ h => by rw [weight_off h, zero_smul])).trans ?_
    refine sum_congr rfl fun w hw => ?_
    have len : hex w ≤ G.width (move G.frame v s) := Rec.Fibre.in_ball.mp hw
    have room : hex (v+w) ≤ 12*G.width s := (Rec.Fibre.hex_add v w).trans (by omega)
    have step := (flat v (v+w) (by omega) room).1
    rw [add_sub_cancel_left] at step
    rw [add_sub_cancel_left, columns, columns, step]
  simp only [FrameAverage.column, FrameAverage.normalize, div_eq_inv_mul, mul_smul]
  rw [← smul_sum, weights_sum size hv, shifted]
  rfl

end Net
end Orient.Vib.Pinned
