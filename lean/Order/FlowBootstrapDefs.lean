import Order.StrongFlow
import Orient.Evo.Rate

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

def periodOp (r : Run) (p : Period) (V : Correction) (n : ℕ) (b : ℝ) :=
  ∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (o : Fin n → Op k), allowed r.a.η p x o →
    |mixed (List.ofFn o) (sector p V σ) x Finset.univ| ≤ b * tree p x o

def expense (r : Run) (j n : ℕ) :=
  if n = 1 then r.a.C * r.a.δ j * r.B₀ j else r.grow j n

def working (r : Run) (j : ℕ) (p : Period) (t : ℝ) :=
  periodOp r p (r.flow j t - r.U j) 1 (2 * expense r j 1) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
    periodOp r p (r.flow j t) n (r.size j n + 2 * expense r j n)

def sources (r : Run) (j : ℕ) (p : Period) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) 1, working r j p t →
    ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∀ k (x : Fin k → Plane) (σ : Fin k → Bits)
      (o : Fin n → Op k), allowed r.a.η p x o →
      (∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j) →
      let F := mixed (List.ofFn o) (sector p (r.flow j t) σ) x Finset.univ
      let G := mixed (List.ofFn o) (sector p (rateField r j t) σ) x Finset.univ
      (n ≤ 6 → |G| ≤ expense r j n * tree p x o) ∧
      (n = 7 → ∀ S : ℝ, 0 ≤ S → periodOp r p (r.flow j t) 7 S →
        ∀ sign : ℝ, |sign| = 1 →
        sign * G ≤ K * (S * tree p x o - sign * F) + expense r j n * tree p x o)

end Orient.Evo
