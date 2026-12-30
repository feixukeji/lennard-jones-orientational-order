import Orient.Evo.Linear

/-! The space of bounded functions on the open coloured sectors with
bounded continuous derivatives through order seven. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

def readSector (p : Period) {k : ℕ} (σ : Fin k → Bits) (w : Cloud → ℝ) (x : Fin k → Plane) :=
  w (Finset.univ.image fun i => (p.wrap (x i),σ i))

def sectorBound (r : Run) (j : ℕ) (p : Period) (w : Cloud → ℝ) (M : ℝ) :=
  (∀ X, |w X| ≤ M) ∧
  ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
    (∀ i l, i ≠ l → r.a.η < sepDist p (x i) (x l)) →
    (∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j) →
    ContDiffAt ℝ 7 (readSector p σ w) x ∧
    ∀ n : ℕ, n ≤ 7 → ‖iteratedFDeriv ℝ n (readSector p σ w) x‖ ≤ M

end Orient.Evo
