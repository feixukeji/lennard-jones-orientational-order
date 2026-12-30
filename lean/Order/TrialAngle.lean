import Order.ProperPolar
import Order.ColumnError
import Orient.Swap.Str.Core

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def idealMotion (t : Plane) (θ l : ℝ) (v : Lattice) := t+rotP θ (triPoint l v)

lemma rotation_cost {l θ α e : ℝ} {F : Plane × Plane} (hl : 0 < l)
    (f : frob (F-basisFit l θ) ≤ e) (g : frob (F-basisFit l α) ≤ e) (v : Lattice) :
    ‖rotP θ (triPoint l v)-rotP α (triPoint l v)‖ ≤ 4*e*rad v := by
  have first (a : ℝ) (h : frob (F-basisFit l a) ≤ e) :
      ‖F.1-rotP a !₂[l,0]‖ ≤ e := le_trans (Real.le_sqrt_of_sq_le
        (le_add_of_nonneg_right (sq_nonneg ‖(F-basisFit l a).2‖))) h
  have unit : !₂[l,0] = l • Rigid.E := by apply plane_ext <;> simp [Rigid.E]
  have step := (norm_sub_le_norm_sub_add_norm_sub (rotP θ !₂[l,0]) F.1
    (rotP α !₂[l,0])).trans (add_le_add ((norm_sub_rev ..).trans_le (first θ f)) (first α g))
  rw [unit,map_smul,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hl.le] at step
  have nn := (norm_nonneg _).trans (first θ f)
  rw [← dist_eq_norm,Rigid.rot_gap,dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (Swap.Str.tri_bounds hl v).2 (norm_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right step (Nat.cast_nonneg (α := ℝ) (rad v)),
    mul_nonneg nn (Nat.cast_nonneg (α := ℝ) (rad v))]

lemma fitted_motion {n : ℕ} {p : Period} {ν : Channel} {t : Plane} {θ l e : ℝ}
    (hn : 1 ≤ n) (hl : 0 < l) (he : 0 ≤ e)
    (ctr : ‖centre n p ν-t‖ ≤ e)
    (mat : frob (matrix n p ν-basisFit l θ) ≤ 4*e/n) :
    frob (matrix n p ν-basisFit l (angle n p ν)) ≤ 4*e/n ∧
    ∀ v ∈ extend (patch n true), ‖idealMotion t θ l v-motion n l p ν v‖ ≤ 129*e := by
  have pol : frob (matrix n p ν-basisFit l (angle n p ν)) ≤ 4*e/n :=
    (closest_polar hl.le _ θ).trans mat
  refine ⟨pol,fun v m => ?_⟩
  have rad_le (w) (h : w ∈ patch n true) : rad w ≤ 7*n := by
    have q : 3*n ≤ 4*rad w ∧ 4*rad w ≤ 25*n := (mem_filter.mp h).2
    omega
  have size : (rad v:ℝ) ≤ 8*n := by
    norm_cast
    rcases mem_union.mp m with m|m
    · have := rad_le v m
      omega
    obtain ⟨⟨w,k⟩,h,rfl⟩ := mem_image.mp m
    have := rad_le w (mem_product.mp h).1
    exact (Swap.spoke_rad w k).2.trans (by omega)
  rw [idealMotion,motion,add_sub_add_comm]
  rw [norm_sub_rev] at ctr
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine (norm_add_le _ _).trans ((add_le_add ctr (rotation_cost hl mat pol v)).trans ?_)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left size (by positivity :
    0 ≤ 4*(4*e/n)))).trans_eq ?_
  field_simp
  ring

lemma mean_stability {D : Finset Lattice} {e : ℝ} (he : 0 ≤ e) {X Y : Patch}
    (h : ∀ v ∈ D, ‖X v-Y v‖ ≤ e) : ‖mean D X-mean D Y‖ ≤ e := by
  rcases D.eq_empty_or_nonempty with rfl|m
  · simpa [mean] using he
  have d : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr m)
  rw [mean,mean,← smul_sub,← sum_sub_distrib,norm_smul,
    Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ d]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end Orient.Rec
