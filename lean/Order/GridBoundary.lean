import Orient.Swap.Str.Interior

noncomputable section
open LJ LJ.Local Real
open scoped Classical RealInnerProductSpace
namespace Orient.Rec
open Concrete Swap Swap.Str

lemma grid_sub (l : ℝ) (v u : Lattice) :
    squareSite l v - squareSite l u = squareSite l (v-u) := by
  apply plane_ext <;> simp [squareSite,mul_sub]

lemma grid_lower {l : ℝ} (hl : 0 < l) {v : Lattice} (hv : v ≠ 0) :
    l ≤ ‖squareSite l v‖ := by
  have nz (k : ℤ) (h : k ≠ 0) : l ≤ |l*(k:ℝ)| := by
    rw [abs_mul,abs_of_pos hl]
    have z : 0 < |k| := abs_pos.mpr h
    exact le_mul_of_one_le_right hl.le (by exact_mod_cast (show (1:ℤ) ≤ |k| by omega))
  by_cases h : v.1 = 0
  · have t : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    exact (nz _ t).trans (PiLp.norm_apply_le (squareSite l v) 1)
  exact (nz _ h).trans (PiLp.norm_apply_le (squareSite l v) 0)

lemma grid_step {l : ℝ} (hl : 0 < l) (v : Lattice) :
    ‖squareSite l v - squareSite l (Concrete.next v)‖ ≤ l := by
  rw [norm_sub_rev,grid_sub]
  unfold Concrete.next
  dsimp only
  split_ifs <;> apply le_of_sq_le_sq _ hl.le <;>
    simp [norm_sq_coord,squareSite]

lemma grid_tri (l : ℝ) (v : Lattice) :
    ‖triPoint l v - squareSite l v‖ ≤ 0.55*‖squareSite l v‖ := by
  have small : (1/2:ℝ)^2 + (√3/2-1)^2 ≤ 0.55^2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have h := mul_le_mul_of_nonneg_right small (sq_nonneg (l*(v.2:ℝ)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq_coord,norm_sq_coord]
  simp only [triPoint,squareSite,PiLp.sub_apply,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  linarith only [h,sq_nonneg (l*(v.1:ℝ))]

lemma grid_close {l θ : ℝ} {P : Patch} {v u : Lattice}
    (bound : ‖P v-P u-rotP θ (triPoint l (v-u))‖ ≤ 0.05*‖squareSite l (v-u)‖) :
    let f := fun z => rotP θ (squareSite l z)
    ‖(P v-P u)-(f v-f u)‖ ≤ 0.6*‖f v-f u‖ := by
  intro f
  unfold f
  rw [← map_sub,grid_sub,LinearIsometryEquiv.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rotP θ (triPoint l (v-u))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  linarith only [bound,grid_tri l (v-u)]

lemma grid_separate {n : ℕ} {u : Lattice} (hu : n < rad u) {l : ℝ}
    (hl : 0 < l) (θ : ℝ) :
    ∃ w, 0 < ‖w‖ ∧ ∀ v ∈ Concrete.boundary n,
      0 < ⟪w,rotP θ (squareSite l v)-rotP θ (squareSite l u)⟫ := by
  have out : ∃ w : Plane, 0 < ‖w‖ ∧ ∀ v ∈ Concrete.boundary n,
      0 < ⟪w,squareSite l v-squareSite l u⟫ := by
    have pos (x : Plane) (j) (e : x j ≠ 0) : 0 < ‖x‖ :=
      norm_pos_iff.mpr (fun h => e (by rw [h]; rfl))
    have left (v) (h : v ∈ Concrete.boundary n) :
        -(n:ℤ) ≤ v.1 ∧ v.1 ≤ n ∧ -(n:ℤ) ≤ v.2 ∧ v.2 ≤ n := by
      rw [boundary_iff,rad] at h
      omega
    unfold rad at hu
    rcases (show u.1 < -(n:ℤ) ∨ (n:ℤ) < u.1 ∨ u.2 < -(n:ℤ) ∨ (n:ℤ) < u.2 by omega) with h|h|h|h
    · refine ⟨!₂[1,0],pos _ 0 one_ne_zero,fun v hv => ?_⟩
      simp [inner_coord,squareSite]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast h.trans_le (left v hv).1) hl
    · refine ⟨!₂[-1,0],pos _ 0 (neg_ne_zero.mpr one_ne_zero),fun v hv => ?_⟩
      simp [inner_coord,squareSite]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast (left v hv).2.1.trans_lt h) hl
    · refine ⟨!₂[0,1],pos _ 1 one_ne_zero,fun v hv => ?_⟩
      simp [inner_coord,squareSite]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast h.trans_le (left v hv).2.2.1) hl
    refine ⟨!₂[0,-1],pos _ 1 (neg_ne_zero.mpr one_ne_zero),fun v hv => ?_⟩
    simp [inner_coord,squareSite]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (left v hv).2.2.2.trans_lt h) hl
  obtain ⟨w,p,e⟩ := out
  refine ⟨rotP θ w,by rwa [LinearIsometryEquiv.norm_map],fun v hv => ?_⟩
  rw [← map_sub,LinearIsometryEquiv.inner_map_map]
  exact e v hv

end Orient.Rec
