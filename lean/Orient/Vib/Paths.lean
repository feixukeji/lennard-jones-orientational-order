import Orient.Vib.Faces
import Orient.Vib.Radial

noncomputable section
open LJ LJ.Local LJ.Low Real
namespace Orient.Vib

private lemma young (a b : Plane) (t : ℝ) :
    t * ‖a+b‖^2 ≤ (t+1)*‖a‖^2+t*(t+1)*‖b‖^2 := by
  simp only [Low.norm_two,PiLp.add_apply]
  linarith [sq_nonneg (a 0-t*b 0),sq_nonneg (a 1-t*b 1)]

lemma power_form (p l : ℝ) (hl : 0 < l) (v : Lattice) (hr : 0 < ‖pt v‖) (a : Plane) :
    bf (pH (p/2) (triPoint l v)) a a =
      p * l^(-p) / l^2 * mode ‖pt v‖ (proj v a) (‖a‖^2) p / ‖pt v‖^2 := by
  rw [bf_pH,pt_scale,norm_smul,Real.norm_of_nonneg hl.le,inner_smul_left]
  simp only [starRingEnd_apply,star_trivial]
  rw [sq_rpow _ (mul_pos hl hr),show 2*(p/2) = p by ring,Real.mul_rpow hl.le hr.le]
  unfold mode proj
  field_simp
  ring

lemma pair_form (m n l : ℝ) (hl : 0 < l) (v : Lattice) (hr : 0 < ‖pt v‖) (a : Plane) :
    bf (HV m n (triPoint l v)) a a =
      wave m n l ‖pt v‖ (proj v a) (‖a‖^2) := by
  rw [bf_HV,power_form _ _ hl _ hr,power_form _ _ hl _ hr,
    show l^(-n) = l^(-m)*l^(m-n) by rw [← Real.rpow_add hl]; congr 1; ring]
  unfold wave factor
  rw [← div_div]
  ring

namespace Crystal
variable {ι : Type} (A : Crystal ι)

lemma grad_nn (v) : 0 ≤ A.grad v := tsum_nonneg fun _ => sq_nonneg _
lemma orbit_nn (v) : 0 ≤ orbit A.grad v :=
  add_nonneg (add_nonneg (A.grad_nn _) (A.grad_nn _)) (A.grad_nn _)

lemma path_add (v w : Lattice) (t : ℝ) :
    t*A.grad (v+w) ≤ (t+1)*A.grad v + t*(t+1)*A.grad w := by
  have d (i) : A.diff (v+w) i = A.diff v i + A.diff w (A.tr v i) := by
    simp only [diff, A.shift]; abel
  exact hasSum_le (fun i => by simp only [Function.comp_apply,d]; apply young)
    ((A.grad_sum (v+w)).mul_left t)
    (((A.grad_sum v).mul_left (t+1)).add (((A.tr v).hasSum_iff.mpr
      (A.grad_sum w)).mul_left (t*(t+1))))

lemma path_orbit (v w : Lattice) (t : ℝ) :
    t*orbit A.grad (v+w) ≤ (t+1)*orbit A.grad v + t*(t+1)*orbit A.grad w := by
  simp only [orbit,R_add]
  linarith [A.path_add v w t,A.path_add (R v) (R w) t,A.path_add (R (R v)) (R (R w)) t]

lemma orbit_R (v : Lattice) : orbit A.grad (R v) = orbit A.grad v := by
  unfold orbit
  rw [R_three,grad_neg]; ring

lemma path_bound (h j : ℕ) (hj : j < h) :
    orbit A.grad (side h j) ≤ (h:ℝ)^2 * orbit A.grad e := by
  induction h generalizing j with
  | zero => omega
  | succ h ih =>
    by_cases hz : h = 0
    · subst h
      have : j = 0 := by omega
      subst j
      norm_num [show side 1 0 = e by decide]
    have p : (0:ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero hz
    obtain ⟨i,w,hi,hw,eq⟩ : ∃ i w, i < h ∧ orbit A.grad w = orbit A.grad e ∧
        side (h+1) j = side h i + w := by
      cases j with
      | zero => exact ⟨0,e,by omega,rfl,by ext <;> simp [side,e]⟩
      | succ j => exact ⟨j,R e,by omega,A.orbit_R e,by ext <;> simp [side,e,R]⟩
    have u := A.path_orbit (side h i) w h
    rw [hw] at u
    rw [eq,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ p
    linarith [mul_le_mul_of_nonneg_left (ih i hi) (show 0 ≤ (h:ℝ)+1 by positivity)]

def hessian (m n l : ℝ) (v : Lattice) :=
  ∑' i, bf (HV m n (triPoint l v)) (A.diff v i) (A.diff v i)

lemma hessian_neg (m n l : ℝ) (v : Lattice) :
    A.hessian m n l (-v) = A.hessian m n l v := by
  unfold hessian
  rw [← (A.tr v).tsum_eq,pt_scale,pt_neg,smul_neg,HV_neg,← pt_scale]
  refine tsum_congr fun i => ?_
  simp [diff_neg,bf]

lemma hessian_eq (m n l : ℝ) (hl : 0 < l) (v : Lattice) (hr : 0 < ‖pt v‖) :
    A.hessian m n l v = wave m n l ‖pt v‖ (A.long v) (A.grad v) := by
  have h (p : ℝ) : HasSum (fun i => mode ‖pt v‖ (proj v (A.diff v i)) (‖A.diff v i‖^2) p)
      (mode ‖pt v‖ (A.long v) (A.grad v) p) :=
    (((A.long_sum v).mul_left (p+2)).sub (A.grad_sum v)).mul_left _
  unfold hessian
  simp_rw [pair_form _ _ _ hl v hr]
  exact (((h m).sub ((h n).mul_left (l^(m-n)))).mul_left (factor m n l) |>.div_const
    ((m-n)*‖pt v‖^2)).tsum_eq

lemma orbit_eq (m n l : ℝ) (hl : 0 < l) (v : Lattice) (hr : 0 < ‖pt v‖) :
    orbit (A.hessian m n l) v = wave m n l ‖pt v‖ (orbit A.long v) (orbit A.grad v) := by
  rw [orbit,A.hessian_eq m n l hl _ hr,A.hessian_eq m n l hl _ (by simpa using hr),
    A.hessian_eq m n l hl _ (by simpa using hr),norm_R,norm_R,norm_R]
  unfold wave mode orbit
  ring

end Crystal
end Orient.Vib
