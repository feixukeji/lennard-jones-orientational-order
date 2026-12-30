import SunHu.Edits

/-! The direction comparison in §9.1. The reference direction can vary
between spokes if its sixth power is the same. -/
open LJ LJ.Local Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace SunHu

theorem toC_ne {v : Plane} (h : v ≠ 0) : toC v ≠ 0 := by
  intro e
  apply h
  ext i
  fin_cases i
  · exact congrArg Complex.re e
  · exact congrArg Complex.im e

theorem unitBond_unit {v : Plane} (h : v ≠ 0) : ‖unitBond v‖ = 1 := by
  rw [unitBond,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (toC_ne h))]

theorem power_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (k : ℕ) :
    ‖z^k - w^k‖ ≤ (k:ℝ)*‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z^(k+1)-w^(k+1) = z^k*(z-w)+(z^k-w^k)*w by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,hz,hw,one_pow,one_mul,mul_one,Nat.cast_succ]
    linarith

theorem compare_ray {v : Plane} (hv : v ≠ 0) {w : ℂ} (hw : ‖w‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    r * ‖sixth v - w^6‖ ≤ 12 * ‖toC v - r*w‖ := by
  have hu := unitBond_unit hv
  have p := mul_le_mul_of_nonneg_left (power_bound hu hw 6) hr.le
  norm_num at p
  have eq : (‖toC v‖:ℂ) * unitBond v = toC v := by
    rw [unitBond,mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr (toC_ne hv))]
  have f : ‖(r:ℂ)*unitBond v - toC v‖ ≤ ‖toC v - r*w‖ := by
    conv_lhs => rhs; rhs; rw [← eq]
    rw [← sub_mul,norm_mul,hu,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have g := abs_norm_sub_norm_le ((r:ℂ)*w) (toC v)
    rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_sub_rev] at g
    exact g
  have b := norm_sub_le_norm_sub_add_norm_sub ((r:ℂ)*unitBond v) (toC v) ((r:ℂ)*w)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at b
  unfold sixth
  linarith

theorem half_sq {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 - (v * conj w).re = ‖v-w‖^2/2 := by
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,hv,hw]
  ring

def spokes (l : ℝ) (X : Config) (x : Plane) :=
  (ringWindow l).points (X.shift (-x))

theorem star_loss {l q : ℝ} {X : Config} {x : Plane} {w : ℂ} (hw : ‖w‖ = 1)
    (ok : good l q (X.shift (-x))) :
    1 - (b l q X x * conj w).re = (∑ v ∈ spokes l X x, ‖sixth v-w‖^2)/12 := by
  let B := spokes l X x
  have c : (B.card:ℝ) = 6 := ok.1
  have eq (v : Plane) (hv : v ∈ B) :
      ‖sixth v-w‖^2 = 2*(1-(sixth v * conj w).re) := by
    have nz : v ≠ 0 := ((Window.mem_points _ _ _).mp hv).2.2
    rw [half_sq (by rw [sixth,norm_pow,unitBond_unit nz,one_pow]) hw]
    ring
  change 1 - (starMark l q B * conj w).re = (∑ v ∈ B, ‖sixth v-w‖^2)/12
  rw [starMark,ite_eq_left (show regular l q B from ok),sum_congr rfl eq,←mul_sum,sum_sub_distrib,sum_const,
    nsmul_eq_mul,c,div_mul_eq_mul_div,sum_mul,Complex.div_ofNat_re,Complex.re_sum]
  ring

theorem block_loss {l q : ℝ} {s : ℕ} {X : Config} {w : ℂ} (hw : ‖w‖ = 1)
    (ok : ∀ x ∈ (tile s).points X, good l q (X.shift (-x))) :
    defect l q s X ≤ (∑ x ∈ (tile s).points X,
      ∑ v ∈ spokes l X x, ‖sixth v-w‖^2)/12 := by
  have t := Complex.re_le_norm (G l q s X * conj w)
  rw [norm_mul,RCLike.norm_conj,hw,mul_one] at t
  unfold defect
  apply (sub_le_sub_left t _).trans
  rw [sum_div]
  apply le_of_eq
  have e := sum_congr (s₁:=(tile s).points X) rfl (fun x h => star_loss hw (ok x h))
  rw [← e,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,G,sum_mul,Complex.re_sum]
  rfl




/-- Sum of squared errors against a single rotated triangular frame.
The lift may choose any period basis. No measurable choice of rotation
is required in this pointwise estimate. -/
def Aligned (l q : ℝ) (s : ℕ) (X : Config) (cost : ℝ) :=
  (∀ x ∈ (tile s).points X, good l q (X.shift (-x))) ∧
  ∃ (r : ℝ) (w : ℂ) (u : Plane → Plane → ℂ), 0 < r ∧ ‖w‖ = 1 ∧
    (∀ x ∈ (tile s).points X, ∀ v ∈ spokes l X x, ‖u x v‖ = 1 ∧ (u x v)^6 = w) ∧
    (∑ x ∈ (tile s).points X, ∑ v ∈ spokes l X x, ‖toC v - r*u x v‖^2) ≤ r^2 * cost

theorem Aligned.loss {l q cost : ℝ} {s : ℕ} {X : Config}
    (a : Aligned l q s X cost) : defect l q s X ≤ 12*cost := by
  obtain ⟨ok,r,w,u,hr,hw,h,dist⟩ := a
  apply (block_loss hw ok).trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 12*r^2)
  rw [show ∀ z : ℝ, 12*r^2*(z/12) = r^2*z from fun z => by ring]
  apply le_trans _ (show 144*(∑ x ∈ (tile s).points X, ∑ v ∈ spokes l X x,
      ‖toC v - r*u x v‖^2) ≤ 12*r^2*(12*cost) by linarith)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro v hv
  obtain ⟨hu,e⟩ := h x hx v hv
  have nz : v ≠ 0 := ((Window.mem_points _ _ _).mp hv).2.2
  rw [← e,←mul_pow]
  apply (pow_le_pow_left₀ (by positivity) (compare_ray nz hu hr) 2).trans
  rw [mul_pow]
  norm_num

end SunHu

