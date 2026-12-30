import Order.JointPairTaylor

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem pair_direction (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ R ≥ r, ∀ z u q v : Plane, R ≤ ‖z‖ →
      |fderiv ℝ (pairJoint a) (z,q) (u,0)| ≤ A/R^8 * (‖u‖/R*‖q‖^2) ∧
      |fderiv ℝ (pairJoint a) (z,q+v) (u,0) - fderiv ℝ (pairJoint a) (z,q) (u,0)| ≤
        A/R^8 * (‖u‖/R*(‖q‖+‖v‖))*‖v‖ := by
  obtain ⟨A,ha,jet⟩ := pair_jet w hr
  obtain ⟨B,hb,cross⟩ := pair_bilinear w hr
  refine ⟨max A B,by positivity,?_⟩
  filter_upwards [jet,cross] with a step mixed
  intro R hR z u q v hz
  have rp := hr.trans_le hR
  have len := hR.trans hz
  have decay {c : ℝ} (hc : 0 < c) (le : c ≤ max A B) : c/‖z‖^8 ≤ max A B/R^8 :=
    (div_le_div_of_nonneg_left hc.le (pow_pos rp 8) (pow_le_pow_left₀ rp.le hz 8)).trans
      (div_le_div_of_nonneg_right le (by positivity))
  have speed := div_le_div_of_nonneg_left (norm_nonneg u) rp hz
  constructor
  · have first := ((step z len q).2.2 u 0).1
    rw [norm_zero,zero_add] at first
    refine first.trans ?_
    calc
      _ = A/‖z‖^8*(‖u‖/‖z‖*‖q‖^2) := by ring
      _ ≤ _ := mul_le_mul (decay ha (le_max_left _ _))
        (mul_le_mul_of_nonneg_right speed (sq_nonneg _)) (by positivity) (by positivity)
  have path (t : ℝ) : (z,q)+t • ((0:Plane),v) = (z,q+t • v) := by ext1 <;> simp
  rw [show (z,q+v) = (z,q)+((0:Plane),v) by ext1 <;> simp]
  refine line_gradient (z,q) (0,v) (u,0) ?_ ?_
  · intro t _
    rw [path]
    exact (step z len _).1
  intro t ht
  have sym : D₂ (pairJoint a) (z,q+t • v) (0,v) (u,0) =
      D₂ (pairJoint a) (z,q+t • v) (u,0) (0,v) :=
    (step z len (q+t • v)).1.isSymmSndFDerivAt (by simp) _ _
  rw [path,sym]
  have size : ‖q+t • v‖ ≤ ‖q‖+‖v‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact (mixed z len (q+t • v) u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (decay hb (le_max_right _ _))
      (mul_le_mul speed size (norm_nonneg _) (by positivity)) (by positivity) (by positivity))
    (norm_nonneg v))

end Orient.Vib.Mod
