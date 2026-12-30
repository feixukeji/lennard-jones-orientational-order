import Order.DynamicOffset

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

def metricGradient (A : Frames b) (phys : Bool) (z : InputVec b) :=
  G.gradient phys (if phys then axesBack A z else (flatten b).symm z)

lemma metricGradient_nn (A : Frames b) (phys : Bool) (z : InputVec b) :
    0 ≤ G.metricGradient A phys z := G.gradient_nn ..

lemma moving_point (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (A : Frames b) (phys : Bool) (z : InputVec b) (s : G.Sites) :
    ‖G.lift ((flatten b).symm z) s.1‖^2 ≤
      pointConstant * (1+log (1+G.distance s)) * G.metricGradient A phys z := by
  by_cases active : s.1 ∈ G.ext.active
  · obtain ⟨i, _, hi⟩ := mem_image.mp active
    let u := if phys then axesBack A z else (flatten b).symm z
    have same : ‖u i‖ = ‖(flatten b).symm z i‖ := by
      unfold u
      split
      · exact (A i).symm.norm_map _
      rfl
    rw [distance, ← hi, G.at_map, G.ext.positions, ← same]
    exact G.log_point hl low hq tc buf ok card pin fixed phys u i
  rw [G.at_pin _ _ active, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have nn := Real.log_nonneg (le_add_of_nonneg_right (G.depth_range hl pin s).1)
  exact mul_nonneg (mul_nonneg pointConstant_pos.le (add_nonneg zero_le_one nn))
    (G.metricGradient_nn A phys z)

lemma angle_point (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (θ : G.Angles) (phys : Bool) (z : InputVec b) {s : G.Sites} {N : ℕ}
    (deep : 12*N ≤ G.distance s) {v : Lattice} (hv : hex v ≤ N) :
    ‖G.misalignment θ s v z‖^2 ≤ 8*pointConstant * G.patchBill θ s N *
      G.metricGradient (G.toFrames θ) phys z := by
  let e := move G.frame v s
  let E := G.metricGradient (G.toFrames θ) phys z
  have en : 0 ≤ E := G.metricGradient_nn _ _ _
  have weight : 1+log (1+G.distance e) ≤ 2*(1+G.distance s)^2 := by
    have gap : G.distance e - G.distance s ≤ 2*hex v := (abs_le.mp (G.distance_gap hl pin s v)).2
    have len : (hex v:ℝ) ≤ N := Nat.cast_le.mpr hv
    have pos := add_pos_of_pos_of_nonneg zero_lt_one (G.depth_range hl pin e).1
    linarith only [Real.log_le_sub_one_of_pos pos, gap, len, deep,
      (G.depth_range hl pin s).1, sq_nonneg (G.distance s)]
  have point := G.moving_point hl low hq tc buf ok card pin fixed (G.toFrames θ) phys z e
  have scaled := point.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left weight pointConstant_pos.le) en)
  refine (G.misalignment_sq θ s v z).trans ?_
  calc
    _ ≤ 4*G.siteTurn θ s e ^ 2 * (pointConstant * (2*(1+G.distance s)^2) * E) :=
      mul_le_mul_of_nonneg_left scaled (by positivity)
    _ = 8*pointConstant * ((1+G.distance s)^2 * G.siteTurn θ s e ^ 2) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (G.patch_twist θ s hv)
        (mul_nonneg (by norm_num) pointConstant_pos.le)) en

end Orient.Vib.Pinned.Net
