import Order.MovingKernel
import Order.ColumnTurn

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

def angleCost (C : ℝ) := (2+288*kernelCost)*fitCost C

lemma angleCost_pos {C : ℝ} (h : 0 < C) : 0 < angleCost C := by
  have := kernelCost_pos
  unfold angleCost fitCost
  positivity

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q C : ℝ} (G : Net b p y l q)

def rotateCost (a : G.Angles) (s : G.Sites) :=
  ‖Fans.direction a s - Fans.direction (G.smoothAngle a) s‖^2

lemma next_direction (a : G.Angles) (s : G.Sites) :
    Fans.direction a (stride G.frame 0 s) = -Fans.direction a (G.fans.back s) := by
  have adj : adjust G.ext.layout 0 s = s := by
    change (s.1,s.2+0) = s
    rw [add_zero]
  rw [stride,Equiv.trans_apply,adj]
  let w := G.fans.back s
  change (rotP (a w.1)).symm (Rigid.T (eu (w.2+(3+ -0)))) =
    -(rotP (a w.1)).symm (Rigid.T (eu w.2))
  rw [neg_zero,add_zero,Rigid.unit_neg,map_neg]

lemma direction_sum {a : G.Angles} {s : G.Sites} {z : Plane}
    (bound : ∀ v ∈ ball (G.width s),
      ‖Fans.direction (G.smoothAngle a) (move G.frame v s) - z‖^2 * (G.width s:ℝ)^2 ≤
        16*kernelCost*G.scatter s a z) :
    ∑ v ∈ ball (G.width s), G.rotateCost a (move G.frame v s) ≤
      (2+288*kernelCost)*G.scatter s a z := by
  let n := G.width s
  have hn : (1:ℝ) ≤ n := by exact_mod_cast G.width_pos s
  have size : ((ball n).card:ℝ) ≤ 9*(n:ℝ)^2 := by
    refine (ball_card n).trans ?_
    rw [show 9*(n:ℝ)^2 = (3*n)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _
  let f := fun a v => ‖Fans.direction a (move G.frame v s) - z‖^2
  have nn : 0 ≤ G.scatter s a z := sum_nonneg fun _ _ => sq_nonneg _
  have near : ∑ v ∈ ball n, f a v ≤ G.scatter s a z :=
    sum_le_sum_of_subset_of_nonneg
      (fun _ hv => Rec.Fibre.in_ball.mpr ((Rec.Fibre.in_ball.mp hv).trans (by unfold n; omega)))
      (fun _ _ _ => sq_nonneg _)
  have cost : ∑ v ∈ ball n, f (G.smoothAngle a) v ≤ 144*kernelCost*G.scatter s a z := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^2)
    rw [sum_mul]
    refine (sum_le_sum bound).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have := kernelCost_pos
    exact (mul_le_mul_of_nonneg_right size
      (by positivity : 0 ≤ 16*kernelCost*G.scatter s a z)).trans_eq (by unfold n; ring)
  have each (v) : G.rotateCost a (move G.frame v s) ≤ 2*f a v + 2*f (G.smoothAngle a) v := by
    let u := Fans.direction a (move G.frame v s)
    let w := Fans.direction (G.smoothAngle a) (move G.frame v s)
    have dist := norm_sub_le_norm_sub_add_norm_sub u z w
    rw [norm_sub_rev z w] at dist
    change ‖u-w‖^2 ≤ 2*‖u-z‖^2+2*‖w-z‖^2
    linarith only [pow_le_pow_left₀ (norm_nonneg _) dist 2,sq_nonneg (‖u-z‖-‖w-z‖)]
  refine (sum_le_sum fun v _ => each v).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [near,cost]

lemma local_angles (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (pin : b.K.Nonempty) (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (hc : 0 < C) (rig : Rec.Fibre.Mesh.DiscreteRigidity C)
    (tol : kernelCost*fitCost C*625*q^2 ≤ 1)
    {a : G.Angles} (ha : G.Close a) (s : G.Sites) :
    (∑ v ∈ ball (G.innerRadius s), G.rotateCost a (move G.frame v s)) ≤
      angleCost C * G.nearby s ∧
    (2 ≤ G.width s → (G.fans.rotation (G.smoothAngle a) s)^2 * (G.width s:ℝ)^4 ≤
      64*kernelCost*fitCost C * G.nearby s) := by
  have pos := G.width_pos s
  by_cases one : G.width s = 1
  · have len : ‖Fans.direction a s‖ = 1 := by simp [Fans.direction,Rigid.unit_norm]
    have eq := G.smooth_direction hl hq tc fixed a s
      (by rw [G.smooth_one a s one,len]; norm_num)
    rw [G.smooth_one a s one,FrameAverage.unit,len,inv_one,one_smul] at eq
    have zero : ball (G.innerRadius s) = {0} := by
      rw [innerRadius,ite_eq_left one]
      ext v
      rw [Rec.Fibre.in_ball,mem_singleton]
      exact ⟨fun h => Rec.Fibre.hex_zero (Nat.eq_zero_of_le_zero h),by rintro rfl; exact le_rfl⟩
    rw [zero,sum_singleton,move_zero,rotateCost,eq,sub_self,norm_zero]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact ⟨mul_nonneg (angleCost_pos hc).le (G.nearby_nn _),by omega⟩
  have large : 2 ≤ G.width s := by omega
  obtain ⟨z,hz,err⟩ := G.rough_field hl hq tc fixed hc rig ha s large
  have h := G.translate hl hq tc fixed s large
  have small : kernelCost * G.scatter s a z ≤ extent (G.width s)^2/4 := by
    rw [← G.sample_error]
    exact small_scatter hc tol (G.rough_small s) (by rw [G.sample_error]; exact err)
  obtain ⟨fit,cost⟩ := G.kernel_fit a s hl pin h hz small
  have kernel := kernelCost_pos
  constructor
  · rw [innerRadius,ite_eq_right one,angleCost,mul_assoc]
    refine le_trans (G.direction_sum (z := z) ?_) (mul_le_mul_of_nonneg_left err (by positivity))
    intro v hv
    rw [G.smooth_direction hl hq tc fixed _ _ (fit v hv).1]
    exact (fit v hv).2
  intro _
  have base := (fit 0 (Rec.Fibre.zero_mem _)).1
  have next := (fit (eu 0) (Rec.Fibre.in_ball.mpr
    ((show hex (eu 0) = 1 by decide).trans_le pos))).1
  rw [move_zero] at base
  rw [stride_single] at next
  rw [← G.smooth_direction hl hq tc fixed a s base,
    ← G.smooth_direction hl hq tc fixed a _ next,G.next_direction] at cost
  rw [Fans.rotation,mul_assoc (64*kernelCost)]
  split
  · exact cost.trans (mul_le_mul_of_nonneg_left err (by positivity))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
  exact mul_nonneg (by positivity) ((show 0 ≤ G.scatter s a z from
    sum_nonneg fun _ _ => sq_nonneg _).trans err)

end Net
end Orient.Vib.Pinned
