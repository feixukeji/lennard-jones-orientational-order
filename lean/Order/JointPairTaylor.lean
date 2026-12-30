import Order.PairTransfer
import Order.PairOffset

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem pair_expansion (w : Window) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ R ≥ r, ∀ z u q v : Plane, R ≤ ‖z‖ → R ≤ ‖z+u‖ →
      let D := ‖u‖/R*‖q‖
      |pair a (z+u) (q+v) - pair a z q - fderiv ℝ (pairJoint a) (z,q) (u,v)| ≤
        A/R^8 * (D^2 + ‖v‖^2) ∧
      ∀ h : Plane, |fderiv ℝ (pair a (z+u)) (q+v) h - fderiv ℝ (pair a z) q h| ≤
        A/R^8 * (D + ‖v‖)*‖h‖ := by
  obtain ⟨A,ha,offset⟩ := pair_offset w hr
  obtain ⟨B,hb,transfer⟩ := pair_transfer w hr
  obtain ⟨C,hc,base⟩ := pair_base w hr
  refine ⟨A+B+2*C,by positivity,?_⟩
  filter_upwards [offset,transfer,base,pair_regular w hr] with a shift move fixed reg
  intro R hR z u q v hz hu D
  have rp := hr.trans_le hR
  have dn : 0 ≤ D := by unfold D; positivity
  obtain ⟨sm,_,_,hess⟩ := fixed (z+u) (hR.trans hu)
  have diag (p b : Plane) : |D₂ (pair a (z+u)) p b b| ≤ C/R^8*‖b‖^2 :=
    (hess p b).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le
      (pow_pos rp 8) (pow_le_pow_left₀ rp.le hu 8)) (sq_nonneg _))
  have force (h : Plane) :
      |fderiv ℝ (pair a (z+u)) q h - fderiv ℝ (pair a z) q h| ≤ B/R^8*D*‖h‖ :=
    move R hR z u q h hz hu
  constructor
  · let F (t : ℝ) := pair a (z+u) (q+t • v)
    have rem : |F 1 - F 0 - deriv F 0| ≤ C/R^8*‖v‖^2 := by
      apply line_remainder
      intro t _
      refine ⟨_,_,(Line.along (sm.contDiffAt (x := q+t • v)) v).congr
        (.of_forall fun s => ?_),diag _ _⟩
      simp only [F,add_smul,add_assoc]
    have first : deriv F 0 = fderiv ℝ (pair a (z+u)) q v :=
      (Line.along (sm.contDiffAt (x := q)) v).first.deriv
    rw [first] at rem
    simp only [F,one_smul,zero_smul,add_zero] at rem
    have grad : fderiv ℝ (pairJoint a) (z,q) (u,v) =
        fderiv ℝ (pairJoint a) (z,q) (u,0) + fderiv ℝ (pair a z) q v := by
      rw [show (u,v) = (u,(0:Plane))+(0,v) by ext1 <;> simp,map_add,
        pair_gradient a (reg z (hR.trans hz) q)]
    have start : |pair a (z+u) q - pair a z q - fderiv ℝ (pairJoint a) (z,q) (u,0)| ≤
        A/R^8*D^2 := shift R hR z u q hz hu
    have total := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add start (force v))) rem)
    refine le_trans (le_of_eq ?_) (total.trans ?_)
    · rw [grad]
      congr 1
      ring
    let M := D^2+‖v‖^2
    have dx : D^2 ≤ M := le_add_of_nonneg_right (sq_nonneg _)
    have mix : D*‖v‖ ≤ M := by
      unfold M
      linarith only [sq_nonneg (D-‖v‖),sq_nonneg D,sq_nonneg ‖v‖]
    have dv : ‖v‖^2 ≤ 2*M := by unfold M; linarith only [sq_nonneg D,sq_nonneg ‖v‖]
    rw [mul_assoc (B/R^8) D]
    calc
      _ ≤ A/R^8*M + B/R^8*M + C/R^8*(2*M) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left dx (by positivity))
          (mul_le_mul_of_nonneg_left mix (by positivity)))
          (mul_le_mul_of_nonneg_left dv (by positivity))
      _ = _ := by unfold M; ring
  intro h
  have inc : |fderiv ℝ (pair a (z+u)) (q+v) h - fderiv ℝ (pair a (z+u)) q h| ≤
      2*(C/R^8)*‖v‖*‖h‖ := by
    refine line_gradient q v h (fun _ _ => sm.contDiffAt) ?_
    intro t _
    refine joint_cross sm.contDiffAt (by positivity) (norm_nonneg v) (norm_nonneg h) v h ?_
    intro b c
    refine (diag _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity))
    simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (b • v) (c • h)
  refine (abs_sub_le _ (fderiv ℝ (pair a (z+u)) q h) _).trans
    ((add_le_add inc (force h)).trans ?_)
  calc
    _ ≤ 2*(C/R^8)*(D+‖v‖)*‖h‖ + (A+B)/R^8*(D+‖v‖)*‖h‖ := by
      have le : B ≤ A+B := le_add_of_nonneg_left ha.le
      have left : D ≤ D+‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
      have right : ‖v‖ ≤ D+‖v‖ := le_add_of_nonneg_left dn
      gcongr
    _ = _ := by ring

end Orient.Vib.Mod
