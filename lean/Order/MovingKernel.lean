import Order.KernelCharge
import Order.ColumnMove

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q C : ℝ} (G : Net b p y l q)
  (a : G.Angles) (s : G.Sites)

def samplesAt (i : Grid (G.width s)) := G.columns a s i.val

lemma sample_error (z : Plane) :
    FrameAverage.error (G.samplesAt a s) z = G.scatter s a z := by
  unfold FrameAverage.error samplesAt columns scatter
  exact (ball _).sum_attach (fun v => ‖Fans.direction a (move G.frame v s)-z‖^2)

theorem make_kernel (hl : 0 < l) (pin : b.K.Nonempty)
    (flat : FlatAt G.frame (12*G.width s) s)
    {z : Plane} (small : kernelCost * FrameAverage.error (G.samplesAt a s) z ≤
      extent (G.width s)^2/4)
    (v : Lattice) (hv : hex v ≤ G.width s) :
    ∃ K : FrameAverage.Kernel (G.samplesAt a s) z (extent (G.width s)) kernelCost,
      K.w = FrameAverage.normalize (weights (G.width s) (G.width (move G.frame v s)) v) ∧
      FrameAverage.column K.w (G.samplesAt a s) = G.smoothColumn a (move G.frame v s) ∧
      kMin * extent (G.width s)^3 ≤ ∑ i, weights (G.width s) (G.width (move G.frame v s)) v i := by
  obtain ⟨up,lo⟩ := G.width_compare hl pin s (v := v) (Rec.Fibre.in_ball.mpr (by omega))
  let w := weights (G.width s) (G.width (move G.frame v s)) v
  have mass : kMin * extent (G.width s)^3 ≤ ∑ i, w i := by
    unfold w
    rw [weights_sum up hv]
    exact kernel_mass lo
  have le (i) : w i ≤ extent (G.width s) := (le_abs_self _).trans (weight_abs up v i)
  let K := normalizedKernel (G.width_pos s) w (fun _ => (weight_bound ..).1) le mass small
  exact ⟨K,rfl,(G.column_move a s flat hv up).symm,mass⟩

theorem kernel_fit (hl : 0 < l) (pin : b.K.Nonempty)
    (flat : FlatAt G.frame (12*G.width s) s) {z : Plane} (hz : ‖z‖ = 1)
    (small : kernelCost * G.scatter s a z ≤ extent (G.width s)^2/4) :
    (∀ v ∈ ball (G.width s),
      0 < ‖G.smoothColumn a (move G.frame v s)‖ ∧
      ‖FrameAverage.unit (G.smoothColumn a (move G.frame v s))-z‖^2*(G.width s:ℝ)^2 ≤
        16*kernelCost*G.scatter s a z) ∧
    principalTurn (FrameAverage.unit (G.smoothColumn a s))
      (FrameAverage.unit (G.smoothColumn a (stride G.frame 0 s))) ^ 2 * (G.width s:ℝ)^4 ≤
        64*kernelCost*G.scatter s a z := by
  have pos := extent_pos (G.width_pos s)
  have grow : (G.width s:ℝ) ≤ extent (G.width s) := by
    unfold extent
    linarith only [Nat.cast_nonneg (α := ℝ) (G.width s)]
  rw [← G.sample_error] at small ⊢
  have mk := G.make_kernel a s hl pin flat small
  constructor
  · intro v mem
    obtain ⟨K,_,eq,_⟩ := mk v (Rec.Fibre.in_ball.mp mem)
    rw [← eq]
    exact ⟨lt_of_lt_of_le (by norm_num) (K.lower pos hz),
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) grow 2) (sq_nonneg _)).trans
        (K.fit pos hz)⟩
  have one := G.width_pos s
  obtain ⟨K,w,eq,mass⟩ := mk 0 (Nat.zero_le _)
  obtain ⟨J,w',eq',mass'⟩ := mk (eu 0) ((show hex (eu 0) = 1 by decide).trans_le one)
  have size := (G.width_compare hl pin s (v := eu 0) (Rec.Fibre.in_ball.mpr
    (by rw [show hex (eu 0) = 1 by decide]; omega))).1
  rw [move_zero] at w eq mass
  rw [stride_single] at w' eq' mass' size
  rw [← eq,← eq']
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) grow 4)
    (sq_nonneg _)).trans (K.angle_gap J pos hz ?_)
  rw [w,w']
  exact kernel_change one size (G.width_step hl pin s 0) mass mass'

end Orient.Vib.Pinned.Net
