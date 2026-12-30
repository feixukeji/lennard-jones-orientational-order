import Orient.Swap.Loc.Feasible
import Orient.Rigid.Plane

/-! The edge part of a star test, with tolerance to a drift in spacing. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {l m τ θ : ℝ} {x : Plane} {y : Fin 6 → Plane} {S : Set Plane}

def basis (l θ : ℝ) (i : Fin 6) := rotP θ (triPoint l (eu i))

lemma basis_norm (hl : 0 < l) (θ : ℝ) (i : Fin 6) : ‖basis l θ i‖ = l := by
  rw [basis,LinearIsometryEquiv.norm_map]
  apply (pow_left_inj₀ (norm_nonneg _) hl.le two_ne_zero).mp
  rw [norm_triPoint_sq,hexNat_cast]
  fin_cases i <;> norm_num [eu]

lemma basis_step (l θ : ℝ) (i : Fin 6) : basis l θ (i+1)-basis l θ i = basis l θ (i+2) := by
  have e : eu (i+1)-eu i = eu (i+2) := by fin_cases i <;> decide
  rw [basis,basis,basis,← map_sub,triPoint_sub,e]

lemma basis_cross (l θ : ℝ) (i : Fin 6) :
    Local.cross (basis l θ i) (basis l θ (i+1)) = (Real.sqrt 3/2)*l^2 := by
  rw [basis,basis,Rigid.rot_cross]
  fin_cases i <;> norm_num [Local.cross,eu,triPoint] <;> ring

lemma star_error (hl : 0 < l) (hm : 0 < m) (ht : τ ∈ Ioc (0:ℝ) 1)
    (drift : |m-l| ≤ l*τ/100) {u v : Plane}
    (eq : ‖v‖ = l) (h : ‖u-v‖ ≤ 2*(l*τ/1000)) : err m u ≤ τ/10 := by
  have t := ht.1
  have b := mul_le_of_le_one_right hl.le ht.2
  have dl := (abs_le.mp drift).1
  have e : |‖u‖-m| ≤ m*τ/40 := by
    have h₁ := (abs_norm_sub_norm_le u v).trans h
    rw [eq] at h₁
    have h₂ := abs_sub_le ‖u‖ l m
    rw [abs_sub_comm l m] at h₂
    linarith [mul_pos hl t,mul_le_mul_of_nonneg_right (by linarith : l/2 ≤ m) t.le]
  have f : ‖u‖+m ≤ 3*m := by
    linarith [(abs_le.mp e).2,mul_le_of_le_one_right hm.le ht.2]
  rw [err,div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < m^2),
    div_le_iff₀ (by positivity),sq_sub_sq,abs_mul,abs_of_pos (by positivity : 0 < ‖u‖+m)]
  exact (mul_le_mul f e (abs_nonneg _) (by positivity)).trans
    (by linarith [mul_pos (sq_pos_of_pos hm) t])

lemma star_area (hl : 0 < l) (hm : 0 < m) (ht : τ ∈ Ioc (0:ℝ) 1)
    (drift : |m-l| ≤ l*τ/100) {u v : Plane} {i : Fin 6}
    (h : ‖u-basis l θ i‖ ≤ l*τ/1000) (g : ‖v-basis l θ (i+1)‖ ≤ l*τ/1000) :
    3/4 ≤ Local.cross u v / m^2 := by
  have b := mul_le_of_le_one_right hl.le ht.2
  have u' : ‖u‖ ≤ 2*l := by
    have e := abs_norm_sub_norm_le u (basis l θ i)
    rw [basis_norm hl] at e
    linarith [(abs_le.mp e).2]
  have e := Rigid.cross_change (basis l θ i) (basis l θ (i+1)) u v
  rw [basis_cross,dist_comm,dist_eq_norm,basis_norm hl,dist_comm,dist_eq_norm] at e
  have d : m ≤ 1.01*l := by linarith [(abs_le.mp drift).2]
  have s : 1.7 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right s (sq_nonneg l),
    mul_le_mul_of_nonneg_right (show ‖u-basis l θ i‖ ≤ l/1000 by linarith) hl.le,
    mul_le_mul u' (show ‖v-basis l θ (i+1)‖ ≤ l/1000 by linarith)
      (norm_nonneg _) (by positivity),pow_le_pow_left₀ hm.le d 2,sq_pos_of_pos hl]

def NoExtra (l : ℝ) (S : Set Plane) (x : Plane) (y : Fin 6 → Plane) :=
  ∀ z ∈ S, z ≠ x → z ∉ range y → 1.4*l ≤ ‖z-x‖

lemma star_perfect (hl : 0 < l) (hm : 0 < m) (ht : τ ∈ Ioc (0:ℝ) 1)
    (drift : |m-l| ≤ l*τ/100)
    (edge : ∀ i, ‖y i-x-basis l θ i‖ ≤ l*τ/1000)
    (far : NoExtra l S x y) {lo hi : ℝ} (low : τ/10 ≤ lo) (lt : lo < hi) :
    Concrete.star S m lo hi 1.3 x y = 1 := by
  have fall_eq {z : Plane} (h : err m z ≤ τ/10) : fall lo hi (err m z) = 1 :=
    step_one ((one_le_div (by linarith : 0 < hi-lo)).mpr (by linarith))
  have turns (i) : fall lo hi (err m (y i-x)) * fall lo hi (err m (y (i+1)-y i)) *
      rise (1/2) (3/4) (Local.cross (y i-x) (y (i+1)-x)/m^2) = 1 := by
    have short := star_error hl hm ht drift (basis_norm hl θ i)
      ((edge i).trans (by linarith [mul_pos hl ht.1]))
    have rim := norm_sub_le (y (i+1)-x-basis l θ (i+1)) (y i-x-basis l θ i)
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_right,basis_step] at rim
    have r := star_error hl hm ht drift (basis_norm hl θ (i+2))
      (rim.trans (by linarith [edge (i+1),edge i]))
    have area := star_area hl hm ht drift (edge i) (edge (i+1))
    rw [fall_eq short,fall_eq r,one_mul,one_mul]
    exact step_one ((one_le_div (by norm_num : 0 < (3:ℝ)/4-1/2)).mpr (by linarith))
  rw [Concrete.star,Finset.prod_eq_one (fun i _ => turns i),one_mul]
  refine (tprod_congr (g := fun _ : S => (1:ℝ)) fun z => ?_).trans tprod_one
  split
  · rfl
  next h =>
    have e := far z z.property (not_or.mp h).1 (not_or.mp h).2
    have u : 1.34 ≤ ‖z.val-x‖/m := (le_div_iff₀ hm).mpr (by
      linarith [(abs_le.mp drift).2,mul_le_of_le_one_right hl.le ht.2])
    exact step_one ((one_le_div (by norm_num : 0 < (1.34:ℝ)-1.3)).mpr (by linarith))

end Orient.Swap
