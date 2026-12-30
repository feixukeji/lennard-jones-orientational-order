import Order.ActionCalculus
import Order.JetLabels
import Orient.Evo.Attempt

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Action
open Swap.Jet Concrete

def summed {α : Type} [MeasurableSpace α] (r : Run) (j : ℕ) (p : Period) (μ : Measure α)
    (F : Cloud → Cloud → Patch → α → ℝ) (X : Cloud) :=
  if r.sectorOK j p X then
    (∑ D ∈ X.powerset, ∑' f : r.labels j (X \ D),
      ∫ x, F (X \ D) D f.val x ∂μ) / (r.a.R j:ℝ)^2
  else 0

def motion (r : Run) (j : ℕ) (p : Period) {α : Type} (F : Cloud → Cloud → Patch → α → ℝ)
    (C D : Cloud) (f : Patch) (x : α) : Fun := fun u =>
  F (Run.move p u C) (Run.move p u D) (relabel r j p f u) x

namespace Average

def Terms {α : Type} [MeasurableSpace α] (r : Run) (j : ℕ) (p : Period)
    (F : Cloud → Cloud → Patch → α → ℝ) (K : ℝ) :=
  ∀ C D, r.sectorOK j p (C ∪ D) → Disjoint C D → ∀ f : r.labels j C,
    Measurable (F C D f.val) ∧ ∀ x, RegularAt (C ∪ D) 7 (motion r j p F C D f.val x) K

end Average
end Orient.Evo.Action
