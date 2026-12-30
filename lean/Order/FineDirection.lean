import Order.GridGradient
import Order.GridOverlap

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete

theorem fine_direction {l l' : ℝ} (hl : 0 < l) (G : Plane) :
    ∃ α : ℝ, ∀ {R s : ℕ} {θ e b : ℝ} {F : Plane},
      0 < R → R ≤ 1000000*s → 0 ≤ b → 0 ≤ e →
      R*|l'-l| ≤ b → s * ‖G-F‖ ≤ b → s * ‖F-rotP θ !₂[l,0]‖ ≤ e →
      ∀ x : Lattice, rad x ≤ 8*R →
      ‖rotP θ (triPoint l x)-rotP α (triPoint l' x)‖ ≤ 40000000*(b+e) := by
  obtain ⟨α,near⟩ := Rigid.turn_to !₂[l,0] G
  refine ⟨α,?_⟩
  intro R s θ e b F _ scale hb he drift close fit x hx
  have best : ‖rotP α !₂[l,0]-G‖ ≤ ‖G-rotP θ !₂[l,0]‖ := by
    rw [← dist_eq_norm,near,norm_sub_rev G]
    simpa only [LinearIsometryEquiv.norm_map] using abs_norm_sub_norm_le (rotP θ !₂[l,0]) G
  have first : ‖rotP θ !₂[l,0]-rotP α !₂[l,0]‖ ≤
      2*(‖G-F‖+‖F-rotP θ !₂[l,0]‖) := by
    rw [norm_sub_rev]
    linarith only [best,norm_sub_le_norm_sub_add_norm_sub (rotP α !₂[l,0]) G (rotP θ !₂[l,0]),
      norm_sub_le_norm_sub_add_norm_sub G F (rotP θ !₂[l,0])]
  have col : (s:ℝ)*‖rotP θ !₂[l,0]-rotP α !₂[l,0]‖ ≤ 2*(b+e) := by
    linarith only [mul_le_mul_of_nonneg_left first (Nat.cast_nonneg (α := ℝ) s),close,fit]
  have unit : ‖(!₂[l,0] : Plane)‖ = l := by
    rw [show !₂[l,0] = l • Rigid.E by apply plane_ext <;> simp [Rigid.E],
      norm_smul,Real.norm_of_nonneg hl.le,Rigid.norm_E,mul_one]
  rw [← dist_eq_norm,Rigid.rot_gap,unit] at col
  have angle : ‖rotP θ (triPoint l x)-rotP α (triPoint l x)‖ ≤ 28000000*(b+e) := by
    have size : (rad x:ℝ) ≤ 8000000*s := by
      exact_mod_cast (show rad x ≤ 8000000*s by omega)
    rw [← dist_eq_norm,Rigid.rot_gap]
    refine (mul_le_mul_of_nonneg_left ((Swap.Str.tri_bounds hl x).2.trans
      (mul_le_mul_of_nonneg_left size (by positivity))) dist_nonneg).trans ?_
    linarith only [col]
  have spacing : ‖rotP α (triPoint l x)-rotP α (triPoint l' x)‖ ≤ 14*b := by
    have size : (rad x:ℝ) ≤ 8*R := by exact_mod_cast hx
    rw [← map_sub,LinearIsometryEquiv.norm_map,triPoint_smul l x,triPoint_smul l' x,
      ← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left ((Swap.Str.tri_bounds one_pos x).2.trans
      (mul_le_mul_of_nonneg_left size (by positivity))) (abs_nonneg _)).trans ?_
    linarith only [drift]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rotP α (triPoint l x)) _).trans ?_
  linarith only [angle,spacing,hb,he]

end Orient.Rec
