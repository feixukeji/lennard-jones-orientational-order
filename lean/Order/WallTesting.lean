import Orient.Vib.Mod.ShortWall

noncomputable section
open Real Finset
namespace Orient.Vib.Mod
open FinVol Cpl

theorem wall_testing {ι : Type} {N : ℕ} {s : ℝ} (S : Finset ι)
    (x y : ι → Vec 4) (Y : ι → Fin N → Vec 4) (n : ℕ) (ζ u H : Fin N → ℝ)
    (e : ∀ j ∈ S, x j - y j = ∑ i, u i • Y j i)
    (h : ∀ i, rows (fun a b => ∑ j ∈ S, wallMatrix n (x j) (y j) (Y j) a b) ζ i ≤ s*H i) :
    let F := fun z : ι → Vec 4 =>
      ∑ j ∈ S, fderiv ℝ (penalty (Radial.join n)) (z j) (∑ i, (ζ i ^ 2 * u i) • Y j i)
    0 ≤ F x - F y + s*(∑ i, H i*(u i)^2) := by
  intro F
  let A (j : ι) := wallMatrix n (x j) (y j) (Y j)
  let M (i k : Fin N) := ∑ j ∈ S, A j i k
  have sym (i k) : M i k = M k i :=
    sum_congr rfl fun j _ => wall_symmetric n (x j) (y j) (Y j) i k
  have pos : 0 ≤ quadratic M (ζ*u) := by
    have split : quadratic M (ζ*u) = ∑ j ∈ S, quadratic (A j) (ζ*u) := by
      simp only [quadratic, M, sum_mul]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [split]
    exact sum_nonneg fun j _ => wall_positive n (x j) (y j) (Y j) _
  have drift (i : Fin N) :
      (∑ j ∈ S, (fderiv ℝ (penalty (Radial.join n)) (x j) (Y j i) -
        fderiv ℝ (penalty (Radial.join n)) (y j) (Y j i))) = ∑ k, M i k * u k := by
    simp only [M, sum_mul]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j hj => wall_drift n (x j) (y j) (Y j) u (e j hj) i
  have work : F x - F y = ∑ i, ζ i ^ 2 * (u i * ∑ k, M i k * u k) := by
    simp only [F, map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, drift, mul_assoc]
  refine (pos.trans (localize M ζ u sym)).trans ?_
  rw [work]
  refine add_le_add le_rfl ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

end Orient.Vib.Mod
