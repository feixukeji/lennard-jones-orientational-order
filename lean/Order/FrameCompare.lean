import Order.GridDisc

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Rec
open Concrete Fibre

lemma frame_average {S : Set Plane} {l : ℝ} {s : ℕ} {P W : Patch}
    (hl : 0 < l) (p : Frame S l s P) (w : Frame S l s W) (eq : P 0 = W 0)
    (T : Plane → Plane) {m : ℕ} (hm : m ≤ 4*s+1) :
    mean (Concrete.ball m) (T ∘ P) = mean (Concrete.ball m) (T ∘ W) := by
  obtain ⟨i, hi⟩ := first_spoke hl p w eq
  have edge : P (1,0) = (W ∘ turn i false) (1,0) := by
    change P (1,0) = W (turn i false (eu 0))
    rw [turn_eu, add_zero, hi]
  have same := p.agree (w.rotate i) hl (by simpa using eq) edge
  rw [← hex_rotated (T ∘ W) m i]
  unfold mean
  congr 1
  exact sum_congr rfl fun v hv =>
    congrArg T (same v (in_ball.mpr ((in_ball.mp hv).trans hm)))

lemma frame_distance {S : Set Plane} {l : ℝ} {s : ℕ} {P : Patch}
    (hl : 0 < l) (p : Frame S l s P) {v : Lattice} (hv : hex v ≤ 4*s+1) :
    ‖P v-P 0‖ ≤ 1.1*l*hex v := by
  generalize he : hex v = n at hv ⊢
  induction n generalizing v with
  | zero => simp [hex_zero he]
  | succ n ih =>
    obtain ⟨u, hu, i, rfl⟩ := predecessor he
    have eu' : hex u = n := by
      have h := hex_add u (eu i)
      rw [he, Rigid.hex_one.mpr (show ∃ k, eu i = eu k from ⟨i, rfl⟩)] at h
      exact le_antisymm (in_ball.mp hu) (by omega)
    have dist := ih eu' (by omega)
    have inner : u ∈ Concrete.ball (4*s) := in_ball.mpr (by omega)
    have step := (abs_le.mp ((p.spokes u inner).length i)).2
    unfold fan at step
    rw [Nat.cast_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P u) _).trans ?_
    linarith only [step, dist, hl]

end Orient.Rec
