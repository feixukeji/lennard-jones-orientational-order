import Order.FlowPrice
import Order.FlowFarDefs
import Order.FlowFace

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Thin

def changeLog (r : Run) (j : ℕ) (p : Period) (t : ℝ) {k : ℕ} (σ : Fin k → Bits)
    (I J F : Finset (Fin k)) (A : Cloud) : SectorFn k :=
  fun y B =>
    let H := ActionMeasure.energy r p (r.flow j t)
    H (sites p σ y (vertex J F B) ∪ A) - H (sites p σ y (vertex I F B))

def regional (r : Run) (j : ℕ) (p : Period) (z : Plane) {k : ℕ} (x : Args k)
    (σ : Fin k → Bits) (I J : Finset (Fin k)) (A : Cloud) :=
  J ⊆ I ∧ (∀ l ∈ I \ J, sepDist p (x l) z ≤ 2*K₀ r.a*r.a.R j) ∧
  (∀ b ∈ A, sepDist p b.1 z ≤ 2*K₀ r.a*r.a.R j) ∧ (∀ b ∈ A, b.1 ∈ p.domain) ∧
  separated p r.a.η (sites p σ x J ∪ A) ∧ Disjoint (sites p σ x J) A

def gap (r : Run) (j : ℕ) (p : Period) (t : ℝ) {k : ℕ} (x : Args k) (σ : Fin k → Bits)
    (l : List (Op k)) (S sign : ℝ) :=
  S * flowTree p (positions x l) - sign * mixed l (sector p (r.flow j t) σ) x Finset.univ

end Orient.Evo.Flow
