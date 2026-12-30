import Order.LocalAngles
import Order.WindowCoverage
import Order.WindowLower

/-! Depth-weighted frame estimate. Averaging is carried out in the
transported lattice axes, on overlapping balls. Each ball contributes
with the inverse square of its radius. -/
noncomputable section
open LJ LJ.Local Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

def frameCost (C : ℝ) := 588 + 2*576*48000*6*angleCost C
def spinCost (C : ℝ) := 16*frameCost C + 64*kernelCost*fitCost C*48000*6

lemma frameCost_pos {C : ℝ} (hc : 0 < C) : 0 < frameCost C := by
  unfold frameCost
  have := angleCost_pos hc
  positivity

lemma spinCost_pos {C : ℝ} (hc : 0 < C) : 0 < spinCost C := by
  have := frameCost_pos hc
  have := kernelCost_pos
  unfold spinCost fitCost
  positivity

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q C : ℝ} (G : Net b p y l q)

def distance (s : G.Sites) := depth p b.K l (G.ext.layout.lift s.1)
def edgeDepth (s : G.Sites) := max (G.distance s) (G.distance (G.fans.back s))

lemma depth_range (hl : 0 < l) (pin : b.K.Nonempty) (s : G.Sites) :
    0 ≤ G.distance s ∧ 1+G.edgeDepth s ≤ 2049*(G.width s:ℝ) := by
  have high (z : G.Sites) : G.distance z < 1024*(G.width z:ℝ) := by
    have f := Nat.lt_floor_add_one (G.distance z/1024)
    change G.distance z < 1024*((⌊G.distance z/1024⌋₊+1:ℕ):ℝ)
    push_cast
    linarith only [f]
  have eq : G.width (stride G.frame 0 s) = G.width (G.fans.back s) := by
    have adj : adjust G.ext.layout 0 s = s := by
      change (s.1,s.2+0) = s
      rw [add_zero]
    rw [stride,Equiv.trans_apply,adj]
    rfl
  have e := (abs_le.mp (G.width_step hl pin s 0)).2
  rw [eq] at e
  have one : (1:ℝ) ≤ G.width s := by exact_mod_cast G.width_pos s
  refine ⟨div_nonneg (Real.iInf_nonneg (fun _ => p.sep_nonneg _ _)) hl.le,?_⟩
  rw [edgeDepth,← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [e,one,high s,high (G.fans.back s)]

lemma move_error (a : G.Angles) (ha : G.Close a) (s : G.Sites) :
    G.fans.mismatch (G.smoothAngle a) s ^ 2 ≤ 98*G.costAt s + 2*G.rotateCost a s := by
  let z := l⁻¹ • G.fans.step s
  let x := Fans.direction a s
  let y := Fans.direction (G.smoothAngle a) s
  have t := norm_sub_le_norm_sub_add_norm_sub z x y
  have e : ‖z-x‖^2 ≤ 49*G.costAt s := ha s
  change ‖z-y‖^2 ≤ _ + 2*‖x-y‖^2
  linarith only [e,pow_le_pow_left₀ (norm_nonneg _) t 2,sq_nonneg (‖z-x‖-‖x-y‖)]

lemma weighted_frame (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (pin : b.K.Nonempty) (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (hc : 0 < C) (rig : Rec.Fibre.Mesh.DiscreteRigidity C)
    (tol : kernelCost*fitCost C*625*q^2 ≤ 1) :
    let D := deviation p l q (b.placed p y)
    ∃ a : G.Angles, spokeError G.fans a ≤ frameCost C * D ∧
      (∑ s, (1+G.edgeDepth s)^2 * G.fans.rotation a s ^ 2) ≤ 2049^2 * spinCost C * D ∧
      ∀ s, 2 ≤ G.width s → G.fans.rotation a s ^ 2 * (G.width s:ℝ)^4 ≤
        64*kernelCost*fitCost C*G.nearby s := by
  intro D
  obtain ⟨a,ha⟩ := G.rough hl hq
  let A := G.smoothAngle a
  have localEst := G.local_angles hl hq tc pin fixed hc rig tol ha
  have sumE : ∑ s, G.costAt s ≤ 6*D := G.total_cost hl hq
  have sumN := (G.nearby_total hl pin).trans
    (mul_le_mul_of_nonneg_left sumE (by norm_num : (0:ℝ) ≤ 48000))
  have change : ∑ s, G.rotateCost a s ≤ 576*(angleCost C*(48000*(6*D))) := by
    refine (G.inner_total hl pin (G.rotateCost a) (fun _ => sq_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sumN (angleCost_pos hc).le)
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (localEst i).1 (sq_nonneg _)
  have fit : spokeError G.fans A ≤ frameCost C * D := by
    rw [← G.fans.mismatch_sum]
    refine (sum_le_sum fun i _ => G.move_error a ha i).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,frameCost]
    linarith only [sumE,change]
  refine ⟨A,fit,?_,fun s => (localEst s).2⟩
  let B := 64*kernelCost*fitCost C
  have bp : 0 < B := by have := kernelCost_pos; unfold B fitCost; positivity
  have single (s) : G.fans.rotation A s ^ 2 * (G.width s:ℝ)^2 ≤
      G.fans.rotation A s ^ 2 + B*(G.nearby s/(G.width s:ℝ)^2) := by
    have pos : (1:ℝ) ≤ G.width s := by exact_mod_cast G.width_pos s
    have nn := G.nearby_nn s
    by_cases one : G.width s = 1
    · rw [one,Nat.cast_one,one_pow,mul_one]
      exact le_add_of_nonneg_right (by positivity)
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact (localEst s).2 (by have := G.width_pos s; omega)
  have total : (∑ s, G.fans.rotation A s ^ 2 * (G.width s:ℝ)^2) ≤ spinCost C*D := by
    refine (sum_le_sum fun i _ => single i).trans ?_
    rw [sum_add_distrib,← mul_sum]
    have t := (G.fans.rotation_sum A G.frame.labels).trans
      (mul_le_mul_of_nonneg_left fit (by norm_num))
    exact (add_le_add t (mul_le_mul_of_nonneg_left sumN bp.le)).trans_eq (by
      unfold spinCost B
      ring)
  rw [mul_assoc (2049^2 : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  obtain ⟨lo,hi⟩ := G.depth_range hl pin s
  have low : 0 ≤ G.edgeDepth s := lo.trans (le_max_left ..)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi 2)
    (sq_nonneg (G.fans.rotation A s))).trans_eq (by ring)

end Net
end Orient.Vib.Pinned
