import Order.GridDisc

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Rec
open Concrete Fibre

namespace LocalChart
variable {S : Set Plane} {v w : Lattice} {l : ℝ} {n : ℕ} {P : Patch}

lemma shift_frame (h : LocalChart S l n v P) {s : ℕ} (d : hex (w-v)+4*s ≤ 4*n) :
    Frame S l s (fun x => P (w+x)) := by
  have inside (a : ℕ) {x : Lattice} (hx : x ∈ Concrete.ball (4*s+a)) :
      w-v+x ∈ Concrete.ball (4*n+a) := by
    refine in_ball.mpr ((hex_add _ _).trans ?_)
    have := in_ball.mp hx
    omega
  have shift (x : Lattice) : v+(w-v+x) = w+x := by rw [← add_assoc,add_sub_cancel]
  have fans (x : Lattice) :
      fan (fun u => P (v+u)) (w-v+x) = fan (fun u => P (w+u)) x := by
    funext i
    simp only [fan,← add_assoc,add_sub_cancel]
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · simpa only [shift] using h.frame.mem _ (inside 1 hx)
  · simpa only [shift,fans] using h.frame.spokes _ (inside 0 hx)
  · simpa only [shift,fans] using h.frame.full _ (inside 0 hx)

theorem rebase (h : LocalChart S l n 0 P) (hl : 0 < l) (v : Lattice)
    {Y : Patch} {s : ℕ} (le : s ≤ n) (other : Frame S l s Y) (e : P 0 = Y 0) :
    ∃ W : Patch, LocalChart S l n v W ∧ ∀ x ∈ Concrete.ball (4*s+1), W (v+x) = Y x := by
  have full : Frame S l n P := by simpa only [zero_add] using h.frame
  have small : Frame S l s P := by
    have d : hex ((0 : Lattice)-0)+4*s ≤ 4*n := by
      simpa [hex,rad] using Nat.mul_le_mul_left 4 le
    simpa only [zero_add] using h.shift_frame d
  obtain ⟨k,hk⟩ := first_spoke hl other small e.symm
  let W : Patch := fun x => P (turn k false (x-v))
  have at_v : (fun x => W (v+x)) = P ∘ turn k false := by
    funext x
    simp only [W,add_sub_cancel_left,Function.comp_apply]
  refine ⟨W,⟨?_,?_,?_⟩,?_⟩
  · rw [at_v]
    exact full.rotate k
  · rw [at_v]
    have inj : Set.InjOn P ↑(Concrete.ball (4*n+1)) := by simpa only [zero_add] using h.inj
    intro x hx y hy eq
    exact turn_inj k (inj ((turn_mem k false).mpr hx) ((turn_mem k false).mpr hy) eq)
  · intro y hy d
    simp only [W,sub_self,turn_zero] at d
    obtain ⟨u,hu,eq⟩ := h.covers y hy d
    refine ⟨v+turn (-k) false u,?_,?_⟩
    · simpa only [add_sub_cancel_left,turn_hex,sub_zero] using hu
    · simp only [W,add_sub_cancel_left,turn_turn,add_neg_cancel,turn_id,eq]
  · have root : (P ∘ turn k false) 0 = Y 0 := by simpa using e
    have first : (P ∘ turn k false) (1,0) = Y (1,0) := by
      change P (turn k false (eu 0)) = _
      rw [turn_eu,add_zero,hk]
    intro x hx
    exact (congrFun at_v x).trans ((small.rotate k).agree other hl root first x hx)

theorem extend_step (h : LocalChart S l n v P) (hl : 0 < l) (hn : 12 ≤ n)
    (d : rad (w-v) ≤ n/4) {Y : Patch} (next : LocalChart S l n 0 Y) (e : Y 0 = P w) :
    ∃ W : Patch, LocalChart S l n w W ∧ ∀ x ∈ gridBox w n, W x = P x := by
  let s := n/2+1
  have bound (u : Lattice) : hex u ≤ 2*rad u := by unfold hex rad; omega
  have room : hex (w-v)+4*s ≤ 4*n := by
    have := bound (w-v)
    unfold s
    omega
  obtain ⟨W,chart,agree⟩ := next.rebase hl w (s := s) (by unfold s; omega)
    (h.shift_frame room) (by simpa only [add_zero] using e)
  refine ⟨W,chart,?_⟩
  intro x hx
  have m : x-w ∈ Concrete.ball (4*s+1) := by
    refine in_ball.mpr ((bound (x-w)).trans ?_)
    have := grid_mem.mp hx
    unfold s
    omega
  simpa only [add_sub_cancel] using agree (x-w) m

end LocalChart
end Orient.Rec
