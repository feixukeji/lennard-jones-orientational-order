import Order.MassLength
import Order.TraceResolution

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Block
open Concrete Cpl FinVol

variable {M N d e : ℕ} {m C H : ℝ}

theorem low_bands (hm : 16 ≤ M) (f : Lattice → Fin N)
    (U : Law d (N*2)) (V : Law e (N*2))
    (box : CommonBox U V (region (square (patchSize M)) f) C M m)
    (small : m*M < 1)
    (first : (levels M f 0).avg U ≤ H)
    (left : ∀ j, j+1 ≤ rootLevel M → (levels M f (j+1)).Dual U C)
    (right : ∀ j, j+1 ≤ rootLevel M → (levels M f (j+1)).Dual V C)
    (cost : ∀ j, j+1 ≤ rootLevel M → ∀ z,
      Cpl.energy U V (levels M f (j+1)).dir z ≤
        C * FinVol.cost (2^(j+1)) (Cpl.factor M m) *
          (region (square (patchSize M)) f).total U V M m z) :
    (∑ j ∈ range (rootLevel M+1), (levels M f j).avg U) -
      (∑ j ∈ range (rootLevel M+1), (levels M f j).avg V) ≤ H + 2*traceCost C := by
  have fac : Cpl.factor M m = 1 := by
    rw [Cpl.factor,max_eq_left small.le,sqrt_one]
  have var (j : ℕ) : C * FinVol.variance (2^j) (Cpl.factor M m) = C := by
    have one : 1 ≤ ((2:ℝ)^j)^8 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    rw [FinVol.variance,fac,one_pow,div_one,min_eq_left one,mul_one]
  have cheaper (j : ℕ) :
      FinVol.cost (2^(j+1)) (Cpl.factor M m) ≤ FinVol.cost (2^j) (Cpl.factor M m) := by
    unfold FinVol.cost
    exact min_le_min_right _ (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) 8))
  let res : Resolution U V (region (square (patchSize M)) f) C M m := {
    levels := rootLevel M
    band := fun j => levels M f (j+1)
    size := fun j hj => ((scale_bounds hm).2.2 j hj.le).1
    left := fun j hj => by rw [var]; exact left j hj
    right := fun j hj => by rw [var]; exact right j hj
    square := fun j hj z => (cost j hj z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cheaper j) box.pos.le)
      (Box.total_nn (zero_lt_one.trans_le box.radius) z)) }
  have gap := (abs_le.mp (FinVol.resolved_trace brascampLieb commonNoise box res)).2
  rw [fac,one_pow,div_one] at gap
  dsimp only [res] at gap
  have nn : 0 ≤ (levels M f 0).avg V := by
    unfold Band.avg Band.power
    exact integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_range_succ',sum_range_succ']
  linarith only [first,nn,gap]

end Orient.Vib.Block
