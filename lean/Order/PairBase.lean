import Order.MotionPressure

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem pair_base (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ z : Plane, r ≤ ‖z‖ →
      ContDiff ℝ 2 (pair a z) ∧
      (∀ q, |pair a z q| ≤ B/‖z‖^8*‖q‖^2) ∧
      (∀ q v, |fderiv ℝ (pair a z) q v| ≤ B/‖z‖^8*‖q‖*‖v‖) ∧
      (∀ q v, |D₂ (pair a z) q v v| ≤ B/‖z‖^8*‖v‖^2) := by
  obtain ⟨C,hC,base⟩ := ideal_bound w hr
  obtain ⟨δ,hδ,perturb⟩ := pair_perturbation w hr one_pos
  have params : ∀ᶠ a in table w, a.w = w ∧ Margin a r ∧ a.pairTol ≤ δ := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hr))] with η hp small
    intro L _ Ct _ ct _
    have ht : 0 < min δ (1/8) := by positivity
    filter_upwards [knobs_large (by decide : 3 < 26) (min δ (1/8))⁻¹] with f hf
    have tol : (f 3)⁻¹ ≤ min δ (1/8) :=
      (inv_anti₀ (inv_pos.mpr ht) hf.le).trans_eq (inv_inv _)
    filter_upwards [eventually_gt_atTop 0] with β hb
    intro t _
    exact ⟨rfl,⟨hp,show 2*η < r by linarith only [show η < r/2 from small],hb,
      inv_pos.mpr ((inv_pos.mpr ht).trans hf),(le_min_iff.mp tol).2⟩,(le_min_iff.mp tol).1⟩
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [params] with a ha
  obtain ⟨hw,mar,small⟩ := ha
  intro z hz
  have sm : ContDiff ℝ 2 (pair a z) := (pair_smooth mar hz).of_le (by norm_num)
  have hess (q v : Plane) : |D₂ (pair a z) q v v| ≤ (1+C)/‖z‖^8*‖v‖^2 := by
    have err := perturb a hw mar.beta ⟨mar.tol,small⟩ z hz q v
    rw [(Line.along (sm.contDiffAt (x := q)) v).second.deriv] at err
    have tri := abs_sub_le (D₂ (pair a z) q v v) (ideal w z v) 0
    rw [sub_zero,sub_zero] at tri
    rw [add_div,add_mul]
    exact tri.trans (add_le_add err (base z hz v))
  have force := pair_force mar hz (by positivity) hess
  refine ⟨sm,fun q => ?_,force,hess⟩
  let g (t : ℝ) := pair a z (t • q)
  let G (t : ℝ) := fderiv ℝ (pair a z) (t • q) q
  have der (t : ℝ) : HasDerivAt g (G t) t := by
    have path : HasDerivAt (fun s : ℝ => s • q) q t := by
      simpa only [zero_add] using Line.affine (0:Plane) q t
    exact ((sm.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t path
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope g G zero_lt_one
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
  have zero : pair a z 0 = 0 := by simp [pair]
  simp only [g,G,one_smul,zero_smul,zero,sub_zero,div_one] at eq
  have le : ‖t • q‖ ≤ ‖q‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  rw [← eq,pow_two,← mul_assoc]
  exact (force _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left le (by positivity)) (norm_nonneg _))

end Orient.Vib.Mod
