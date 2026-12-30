import Orient.Vib.Mod.Average
import Orient.Vib.Mod.Footprint
import Orient.Vib.Cpl.Cutoff

/-! The positive part of the common Hessian coming from the walls.
`Y` lists the images of each chart coordinate under one common test. -/
noncomputable section
open Finset Orient.Vib.FinVol Orient.Vib.Cpl
open scoped Classical
namespace Orient.Vib.Mod

variable {m M L k : ℕ}

def wallMatrix (n : ℕ) (x y : Vec 4) (Y : Fin m → Vec 4) (i j : Fin m) :=
  avgH (penalty (Radial.join n)) x y (Y j) (Y i)

lemma wall_symmetric (n : ℕ) (x y : Vec 4) (Y : Fin m → Vec 4) (i j : Fin m) :
    wallMatrix n x y Y i j = wallMatrix n x y Y j i :=
  avgH_symm (penalty_smooth (Radial.join_mem n)) _ _ _ _

lemma wall_positive (n : ℕ) (x y : Vec 4) (Y : Fin m → Vec 4) (v : Fin m → ℝ) :
    0 ≤ quadratic (wallMatrix n x y Y) v := by
  have h := (avg_wall n x y (∑ i, v i • Y i)).1
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,mul_sum] at h
  unfold quadratic wallMatrix
  exact h.trans_eq (sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring)

lemma wall_drift (n : ℕ) (x y : Vec 4) (Y : Fin m → Vec 4) (v : Fin m → ℝ)
    (he : x-y = ∑ j, v j • Y j) (i : Fin m) :
    fderiv ℝ (penalty (Radial.join n)) x (Y i) - fderiv ℝ (penalty (Radial.join n)) y (Y i) =
      ∑ j, wallMatrix n x y Y i j * v j := by
  rw [← avgH_drive (penalty_smooth (Radial.join_mem n)),he]
  simp only [wallMatrix,map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma wall_row (n : ℕ) (x y : Vec 4) (Y : Fin m → Vec 4) (h : ∀ i, ‖Y i‖ ≤ 1)
    (ζ : Fin m → ℝ) (i : Fin m) :
    rows (wallMatrix n x y Y) ζ i ≤
      560*(Radial.strength (Radial.join n) ‖x‖+Radial.strength (Radial.join n) ‖y‖) *
        impact ζ i Y := by
  unfold impact rows
  split
  · rename_i hi; simp [wallMatrix,hi]
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro j _
  split
  · exact mul_le_mul_of_nonneg_right (avg_wall_entry n x y (h j) (h i)) (sq_nonneg _)
  rename_i hj
  simp [wallMatrix,not_ne_iff.mp hj]

variable {ι : Type} {a : Params} {s : ℝ} {ζ : Fin m → ℝ} {S : Finset ι}
    {r : Fin m → Sites M} {q : Fin m → Sites L}

lemma sum_rows (S : Finset ι) (A : ι → Fin m → Fin m → ℝ) (ζ : Fin m → ℝ) (i : Fin m) :
    rows (fun j l => ∑ p ∈ S, A p j l) ζ i ≤ ∑ p ∈ S, rows (A p) ζ i := by
  unfold rows
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)

theorem short_wall_rows (hr : Twice r) (hq : Twice q) (hs : 0 ≤ s) (n : ℕ)
    (x : Vec (dim M)) (y : Vec (dim L)) (f : ι → Idx M k) (g : ι → Idx L k)
    (hf : Set.InjOn f ↑S) (hg : Set.InjOn g ↑S)
    (wf : ∀ j ∈ S, Oscillation s ζ r (f j)) (wg : ∀ j ∈ S, Oscillation s ζ q (g j))
    (Y : ι → Fin m → Vec 4) (hu : ∀ j ∈ S, ∀ i, ‖Y j i‖ ≤ 1)
    (hy : ∀ j ∈ S, ∀ i, Y j i ≠ 0 → f j ∈ incident (r i) k ∧ g j ∈ incident (q i) k)
    (i : Fin m) :
    rows (fun u v => ∑ j ∈ S, wallMatrix n (wallOp a (f j) x) (wallOp a (g j) y)
      (Y j) u v) ζ i ≤
      s*(90720*(multiplierAt a n k 4 (r i) x + multiplierAt a n k 4 (q i) y)) := by
  have b := weighted_impact (a := a) hr hs n x f hf wf Y
    (fun j hj u h => (hy j hj u h).1) i
  have c := weighted_impact (a := a) hq hs n y g hg wg Y
    (fun j hj u h => (hy j hj u h).2) i
  refine (sum_rows S (fun j => wallMatrix n (wallOp a (f j) x) (wallOp a (g j) y) (Y j))
    ζ i).trans ((sum_le_sum fun j hj => wall_row n _ _ _ (hu j hj) ζ i).trans ?_)
  simp_rw [mul_assoc (560:ℝ),add_mul,← mul_sum,sum_add_distrib]
  unfold strength at b c
  linarith only [b,c]

end Orient.Vib.Mod
