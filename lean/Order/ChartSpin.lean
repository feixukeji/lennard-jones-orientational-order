import Order.MovingAxes
import Order.WallVariance

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Wedge

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {N : ℕ} {s : G.Sites} {v : Lattice}

def totalTwist (a : G.Angles) :=
  ∑ s, (1+G.edgeDepth s)^2 * G.fans.rotation a s ^ 2

lemma totalTwist_nn (a : G.Angles) : 0 ≤ G.totalTwist a :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma column_step (a : G.Angles) (chart : G.chartAt s (N+1)) (hv : v ∈ ball N)
    (i : Fin 6) :
    ‖G.columnsAt a s (v+eu i) - G.columnsAt a s v‖^2 ≤
      4*G.fans.rotation a (adjust G.ext.layout i (move G.frame v s)) ^ 2 := by
  let j := move G.frame v s
  let e := adjust G.ext.layout i j
  have next := (chart.1 _ _ ((Rec.Fibre.in_ball.mp hv).trans (Nat.le_succ N))
    (Rec.Fibre.in_ball.mp (Rec.Fibre.step_mem hv i))).1
  rw [add_sub_cancel_left,stride_single] at next
  have live : ∃ r, G.fans.Opposite e r := by
    by_contra miss
    have stay : (move G.frame (v+eu i) s).1 = (move G.frame v s).1 := by
      rw [← next]
      change (G.fans.back e).1 = e.1
      rw [Fans.back,dite_eq_right miss]
    have eq : v+eu i = v := chart.2 (Rec.Fibre.step_mem hv i)
      (Rec.Fibre.in_ball.mpr ((Rec.Fibre.in_ball.mp hv).trans (Nat.le_succ N))) stay
    have zero : eu i = 0 := add_left_cancel (eq.trans (add_zero v).symm)
    have len : hex (eu i) = 1 := Rigid.hex_one.mpr ⟨i,rfl⟩
    rw [zero] at len
    exact Nat.zero_ne_one len
  obtain ⟨r,opp⟩ := live
  have shift : adjust G.ext.layout i (stride G.frame i j) = stride G.frame 0 e := by
    simpa only [add_zero] using (stride_turn G.frame i 0 j).symm
  have step : Fans.direction a (adjust G.ext.layout i (stride G.frame i j)) =
      rotP (G.fans.rotation a e) (Fans.direction a e) := by
    rw [shift,G.next_direction,G.fans.rotate_direction a G.frame.labels opp,
      G.fans.back_eq G.frame.labels opp]
  unfold columnsAt
  rw [← next]
  change ‖Fans.direction a (stride G.frame i j)-Fans.direction a j‖^2 ≤ 4*G.fans.rotation a e^2
  rw [← (symmetry i false).Q.norm_map,map_sub,← direction_add,← direction_add,step]
  have unit : ‖Fans.direction a e‖ = 1 := by simp [Fans.direction,Rigid.unit_norm]
  have h := pow_le_pow_left₀ (norm_nonneg _) (turn_bound (G.fans.rotation a e)
    (Fans.direction a e)) 2
  rw [unit,mul_one,mul_pow,sq_abs] at h
  exact h.trans_eq (by norm_num)

end Orient.Vib.Pinned.Net
