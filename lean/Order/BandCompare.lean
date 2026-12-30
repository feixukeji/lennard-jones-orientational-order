import Order.LocalDual
import Order.BandGap
import Order.DetailEnergy

/-! At small mass the constant band on the reference side is
nonnegative and can be discarded in a one-sided trace comparison.
All other bands use the same coupling. -/
noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Block
open Concrete Cpl FinVol

variable {M N d e : ℕ} {t C H : ℝ}

def bandTrace (M : ℕ) (f : Lattice → Fin N) (U : Law d (N*2)) :=
  ∑ j ∈ range (rootLevel M+1), (levels M f j).avg U

theorem compare_bands (hm : 16 ≤ M) (ht : 0 < t) (hc : 65536 ≤ C)
    (f : Lattice → Fin N) (U : Law d (N*2)) (V : Law e (N*2))
    (box : CommonBox U V (region (square (patchSize M)) f) C M (√(2*t)))
    (first : √(2*t)*M < 1 → (levels M f 0).avg U ≤ H)
    (duals : ∀ j ≤ rootLevel M, j ≠ 0 ∨ 1 ≤ √(2*t)*M →
      let B := C*variance (2^j) (Cpl.factor M (√(2*t)))
      (levels M f j).Dual U B ∧ (levels M f j).Dual V B) :
    bandTrace M f U - bandTrace M f V ≤
      if 1 ≤ √(2*t)*M then 2*traceCost C / (Cpl.factor M (√(2*t)))^5 else H+2*traceCost C := by
  split
  next large =>
    have enough := (mass_iff (by omega) ht).mpr large
    let R : Resolution U V (region (square (patchSize M)) f) C M (√(2*t)) := {
      levels := rootLevel M+1
      band := levels M f
      size := fun j hj => ((scale_bounds hm).2.2 j (Nat.le_of_lt_succ hj)).1
      left := fun j hj => (duals j (Nat.le_of_lt_succ hj) (.inr large)).1
      right := fun j hj => (duals j (Nat.le_of_lt_succ hj) (.inr large)).2
      square := fun _ hj => square_levels hm enough hc f U V hj }
    exact (abs_le.mp (resolved_trace brascampLieb commonNoise box R)).2
  next small =>
    have lt := lt_of_not_ge small
    have detail (j) (hj : j+1 ≤ rootLevel M) :
        (levels M f (j+1)).Dual U C ∧ (levels M f (j+1)).Dual V C := by
      have h := duals (j+1) hj (.inl (by omega))
      have le : C*variance (2^(j+1)) (Cpl.factor M (√(2*t))) ≤ C :=
        mul_le_of_le_one_right box.pos.le (min_le_left ..)
      exact ⟨band_cap _ _ h.1 le,band_cap _ _ h.2 le⟩
    exact low_bands hm f U V box lt (first lt) (fun j hj => (detail j hj).1)
      (fun j hj => (detail j hj).2) (fun _ hj => detail_energy hm lt hc f U V hj)

end Orient.Vib.Block
