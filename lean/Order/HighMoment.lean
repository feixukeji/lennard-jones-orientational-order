import Order.SmallLists
import Orient.Couple

noncomputable section
open LJ MeasureTheory Real
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod
open Concrete Cpl

theorem even_moment {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ {d : ℕ} {F : Vec d → ℝ} {P : Measure (Vec d)},
      SmoothEnergy F → Boltzmann F P → ∀ (A : Vec d →L[ℝ] ℝ) (r : ℝ), 0 < r →
      (∀ x v, (A v)^2 ≤ c*r^2*D₂ F x v v) → (∫ z, A z ∂P) = 0 →
      Budget P (fun z => (A z)^32) (K*r^32) := by
  let H : ℝ := Nat.factorial 32
  have hH : 0 < H := Nat.cast_pos.mpr (Nat.factorial_pos 32)
  refine ⟨2 * H * exp (c/2), by positivity, ?_⟩
  intro d F P sm hp A r hr bound mean
  have mg := linear_concentration brascampLieb sm hp A (show 0 ≤ c*r^2 by positivity) bound mean
  let g (t : ℝ) (z : Vec d) := exp (t * A z)
  have moment (t : ℝ) (ht : t^2 = (r⁻¹)^2) : Budget P (g t) (exp (c/2)) := by
    refine ⟨mg.integrable_exp_mul t, ?_⟩
    have e : c*r^2*t^2/2 = c/2 := by rw [ht, inv_pow]; field_simp
    exact (mg.mgf_le t).trans_eq (congrArg exp e)
  have budget := ((moment r⁻¹ rfl).add (moment (-r⁻¹) (neg_sq _))).mul
    (mul_nonneg hH.le (pow_nonneg hr.le 32))
  have major (z : Vec d) : (A z)^32 ≤ H*r^32 * (g r⁻¹ z + g (-r⁻¹) z) := by
    let y := r⁻¹ * A z
    have poly : |y|^32 / H ≤ exp |y| := pow_div_factorial_le_exp _ (abs_nonneg y) 32
    rw [Even.pow_abs (by decide : Even 32), div_le_iff₀' hH] at poly
    have both : exp |y| ≤ g r⁻¹ z + g (-r⁻¹) z := by
      unfold g
      rw [neg_mul]
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (exp_pos _).le
    have scale : r*y = A z := mul_inv_cancel_left₀ hr.ne' _
    calc
      (A z)^32 = r^32 * y^32 := by rw [← mul_pow, scale]
      _ ≤ r^32 * (H * (g r⁻¹ z + g (-r⁻¹) z)) :=
        mul_le_mul_of_nonneg_left (poly.trans (mul_le_mul_of_nonneg_left both hH.le)) (by positivity)
      _ = _ := by rw [← mul_assoc, mul_comm (r^32)]
  have int := budget.1.mono_nonneg (f := fun z => (A z)^32) (by fun_prop)
    (.of_forall fun _ => by positivity) (.of_forall major)
  exact (budget.major int major).mono (le_of_eq (by ring))

end Orient.Vib.Mod
