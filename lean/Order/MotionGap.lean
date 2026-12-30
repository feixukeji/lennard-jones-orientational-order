import Order.GridFit
import Order.SquareOscillation

/-! Compare affine motions at two separated interior sites. A fixed
number of overlapping squares will be used on the annulus. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete

def rigidAt (P : Patch) (v : Lattice) (n : ℕ) (θ l : ℝ) : Patch :=
  idealMotion (mean (gridBox v n) (P - idealMotion 0 θ l)) θ l

def axisStep (n : ℕ) : Lattice := (n/3 : ℕ) • (1,0)

lemma axis_step (n : ℕ) : rad (axisStep n) = n/3 := by
  unfold axisStep
  generalize n/3 = k
  simp [rad]

lemma tri_axis (n : ℕ) (l : ℝ) :
    triPoint l (axisStep n) = (↑(n/3 : ℕ)*l : ℝ) • Rigid.E := by
  unfold axisStep
  generalize n/3 = k
  apply plane_ext <;> simp [triPoint,Rigid.E]
  ring

lemma rigid_offset (t : Plane) (θ l : ℝ) (v w : Lattice) :
    idealMotion t θ l v - idealMotion t θ l w = rotP θ (triPoint l (v-w)) := by
  rw [idealMotion,idealMotion,add_sub_add_left_eq_sub,← map_sub,triPoint_sub]

lemma rigid_gap {t u : Plane} {θ φ l e : ℝ} {n D : ℕ} {v z : Lattice}
    (hl : 0 < l) (hn : 12 ≤ n) (d : rad (z-v) ≤ D*n)
    (atV : ‖idealMotion t θ l v-idealMotion u φ l v‖ ≤ e)
    (atW : ‖idealMotion t θ l (v+axisStep n)-idealMotion u φ l (v+axisStep n)‖ ≤ e) :
    ‖idealMotion t θ l z-idealMotion u φ l z‖ ≤ (1+16*D)*e := by
  let A := idealMotion t θ l
  let B := idealMotion u φ l
  let a := ‖rotP θ Rigid.E-rotP φ Rigid.E‖
  have rot (x : Lattice) : ‖(A x-B x)-(A v-B v)‖ = a*‖triPoint l (x-v)‖ := by
    rw [sub_sub_sub_comm,rigid_offset,rigid_offset,← dist_eq_norm,Rigid.rot_gap,dist_eq_norm]
  have e₀ := (norm_nonneg _).trans atV
  have sep : a * (↑(n/3 : ℕ)*l) ≤ 2*e := by
    have h := (norm_sub_le (A (v+axisStep n)-B (v+axisStep n)) (A v-B v)).trans
      (add_le_add atW atV)
    rw [rot,add_sub_cancel_left,tri_axis,norm_smul,Real.norm_of_nonneg (by positivity),
      Rigid.norm_E,mul_one,← two_mul] at h
    exact h
  have nle : n ≤ 4*(n/3) := by omega
  have bound : (rad (z-v):ℝ) ≤ D*(4*↑(n/3 : ℕ)) := by
    exact_mod_cast d.trans (Nat.mul_le_mul_left D nle)
  have le := mul_le_mul_of_nonneg_left (((Swap.Str.tri_bounds hl (z-v)).2).trans
    (mul_le_mul_of_nonneg_left bound (by positivity))) (show 0 ≤ a from norm_nonneg _)
  refine (norm_le_norm_sub_add (A z-B z) (A v-B v)).trans ?_
  rw [rot]
  change ‖A v-B v‖ ≤ e at atV
  linarith only [le,atV,mul_le_mul_of_nonneg_left sep (Nat.cast_nonneg (α := ℝ) D),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) D) e₀]

lemma rigid_mean {P : Patch} {v : Lattice} {n : ℕ} {θ l e : ℝ}
    (hn : 0 < n) (he : 0 ≤ e)
    (energy : gridEnergy (P-idealMotion 0 θ l) v n ≤ e^2)
    {D : Finset Lattice} (big : n^2 ≤ 16*D.card) (sub : D ⊆ gridBox v n) :
    ‖mean D (P- rigidAt P v n θ l)‖ ≤ 24*e := by
  let Z := P-idealMotion 0 θ l
  have pos : 0 < n^2 := by positivity
  have nz : D.Nonempty := card_pos.mp (by omega)
  have eq : P-rigidAt P v n θ l = fun x => Z x - mean (gridBox v n) Z := by
    funext x
    simp only [rigidAt,Z,Pi.sub_apply,idealMotion,zero_add]
    abel
  rw [eq,mean_minus _ _ nz]
  exact mean_gap hn he big sub ((square_oscillation hn _ _).trans
    (mul_le_mul_of_nonneg_left energy (by positivity)))

lemma rigid_shift_mean (P : Patch) (v : Lattice) (n : ℕ) (θ l : ℝ) (D : Finset Lattice)
    (h : D.Nonempty) :
    mean D (P-rigidAt P v n θ l) =
      mean D (P-idealMotion 0 θ l) - mean (gridBox v n) (P-idealMotion 0 θ l) := by
  rw [← mean_minus _ _ h]
  refine congrArg (mean D) ?_
  funext x
  simp only [rigidAt,Pi.sub_apply,idealMotion,zero_add]
  abel

end Orient.Rec
