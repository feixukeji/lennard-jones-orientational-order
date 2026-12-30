import Order.PairSlots

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma pair_angle (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    (s : G.Sites) {v : Lattice} (hv : v ≠ 0) (phys : Bool) (x : InputVec b) :
    ‖G.shiftRead θ s x v‖^2 ≤
      2020*pointConstant * G.pairCharge θ s v * G.metricGradient (G.toFrames θ) phys x := by
  have nn := G.metricGradient_nn (G.toFrames θ) phys x
  by_cases deep : G.pairDeep s v
  · rw [pairCharge, ite_eq_left deep]
    refine (G.angle_point hl low hq tc buf ok card pin fixed θ phys x
      (G.deep_length deep) (le_rfl : hex v ≤ hex v)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) pointConstant_pos.le) (G.patchBill_nn ..)) nn
  rw [pairCharge, ite_eq_right deep]
  by_cases touch : G.touches s v
  case neg => simp [touch, (G.pair_inactive θ s v touch x).2.2]
  rw [ite_eq_left touch]
  let e := move G.frame v s
  have unit : 1 ≤ ‖pt v‖ := Mod.tri_le hv 1
  have dist : G.distance e ≤ 503*‖pt v‖ := by
    have gap : G.distance e - G.distance s ≤ 2*hex v := (abs_le.mp (G.distance_gap hl pin s v)).2
    unfold pairDeep at deep
    linarith only [not_le.mp deep, gap, route_length v, unit]
  have weight : 1+log (1+G.distance e) ≤ 505*‖pt v‖^2 := by
    have pos := add_pos_of_pos_of_nonneg zero_lt_one (G.depth_range hl pin e).1
    linarith only [Real.log_le_sub_one_of_pos pos, dist, unit, sq_nonneg (‖pt v‖-1)]
  have point := G.moving_point hl low hq tc buf ok card pin fixed (G.toFrames θ) phys x e
  have scaled := point.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left weight pointConstant_pos.le) nn)
  have turn : ‖G.shiftRead θ s x v‖ ≤ 2*‖G.lift ((flatten b).symm x) e.1‖ := by
    rw [shiftRead, G.misalignment_eq]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map, components, LinearIsometryEquiv.norm_map, two_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) turn 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left scaled (by norm_num : (0:ℝ) ≤ 2^2)).trans_eq (by ring)

end Orient.Vib.Pinned.Net
