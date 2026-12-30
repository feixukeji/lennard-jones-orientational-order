import Order.BlockScale
import Order.BlockRead
import Order.BlockPower
import Order.BlockOscillation
import Order.BlockWindow

/-! Nested orthogonal averages on a square, in steps of four binary
levels. Index zero is the constant band. -/
noncomputable section
open LJ Finset
open scoped RealInnerProductSpace Classical
namespace Orient.Vib.Block
open Concrete FinVol

variable {N M j : ℕ}

def part (M : ℕ) (P : Patch) : ℕ → Patch
  | 0 => proj (patchSize M) P
  | k+1 => proj (blockSize M (k+1)) P - proj (blockSize M k) P

def direction (M : ℕ) (f : Lattice → Fin N) : ℕ → Lattice → Fin 2 → Vec (N*2)
  | 0 => averageAxis f (patchSize M)
  | k+1 => fun i d => averageAxis f (blockSize M (k+1)) i d - averageAxis f (blockSize M k) i d

def levels (M : ℕ) (f : Lattice → Fin N) (j : ℕ) :=
  bands (patchSize M) (direction M f j)

lemma size_pos (M : ℕ) : 0 < patchSize M := by unfold patchSize; positivity
lemma scale_pos (M j : ℕ) : 0 < blockSize M j := by unfold blockSize; positivity

lemma scale_div (M j : ℕ) : blockSize M j ∣ patchSize M :=
  pow_dvd_pow 16 (Nat.sub_le _ _)

lemma read_direction (M : ℕ) (f : Lattice → Fin N) (L : Read N) (j : ℕ)
    (i : Lattice) (d : Fin 2) :
    L (direction M f j i d) = part M (field f L) j i d := by
  cases j <;> simp only [direction,part,LinearMap.map_sub,average_read,Pi.sub_apply,PiLp.sub_apply]

lemma level_mass (M : ℕ) (f : Lattice → Fin N) (L : Read N) (j : ℕ) :
    (∑ i, (L ((levels M f j).dir i))^2) =
      Swap.Str.mass₂ (square (patchSize M)) (part M (field f L) j) / (patchSize M:ℝ)^2 :=
  read_band _ _ _ _ (read_direction M f L j)

lemma expansion (P : Patch) (hj : j ≤ rootLevel M) :
    (∑ k ∈ range (j+1), part M P k) = proj (blockSize M j) P := by
  induction j with
  | zero => simp [part,blockSize,patchSize]
  | succ j ih => rw [sum_range_succ,ih (by omega),part,add_sub_cancel]

lemma power (P : Patch) (hj : j ≤ rootLevel M) :
    let S := square (patchSize M)
    (∑ k ∈ range (j+1), Swap.Str.mass₂ S (part M P k)) =
      Swap.Str.mass₂ S (proj (blockSize M j) P) := by
  intro S
  induction j with
  | zero => simp [part,blockSize,patchSize]
  | succ j ih =>
    have dv : blockSize M (j+1) ∣ blockSize M j := by rw [scale_step hj]; exact dvd_mul_left _ _
    rw [sum_range_succ,ih (by omega),part]
    exact (power_split (scale_pos _ _) (scale_pos _ _) dv (scale_div M j) P).symm

lemma parseval (P : Patch) (M : ℕ) :
    (∑ j ∈ range (rootLevel M+1), Swap.Str.mass₂ (square (patchSize M)) (part M P j)) =
      Swap.Str.mass₂ (square (patchSize M)) P := by
  rw [power P le_rfl,show blockSize M (rootLevel M) = 1 by simp [blockSize],one]

end Orient.Vib.Block
