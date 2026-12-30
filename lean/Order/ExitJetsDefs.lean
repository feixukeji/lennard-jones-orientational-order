import Order.JetMotion
import Orient.Swap.Inflow

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

def preliminaryJets (a : Params) (U : Correction) (j d : ℕ) (p : Period) :=
  ∀ i ≤ j, ∀ z : Plane, ∀ Y : Cloud, separated p a.η Y → (∀ x ∈ Y, x.1 ∈ p.domain) →
    Here Y id 8 (fun u => (run a U).prelim i p z (Run.move p u Y)) ((a.R j:ℝ)^d)

def localMove (p : Period) (u : Map) (moving : Bool) (A : Cloud) :=
  if moving then Run.move p u A else A

def exitJets (a : Params) (U : Correction) (j d : ℕ) (p : Period) (z : Plane) :=
  ∀ C A B : Cloud, (∀ x ∈ C ∪ A ∪ B, x.1 ∈ p.domain) →
    separated p a.η (C ∪ A) → separated p a.η (C ∪ B) →
    Disjoint C A → Disjoint C B →
    (∀ x ∈ A ∪ B, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) →
    ∀ X : Cloud, ∀ moving : Bool,
    let r := run a U
    let Y := fun u => Run.move p u C ∪ A
    let Z := fun u => Run.move p u C ∪ localMove p u moving B
    Bound X 8 (fun u => r.chem j p (Y u) - r.chem j p (Run.move p u C)) ((a.R j:ℝ)^d) ∧
    Bound X 8 (fun u => r.exitRate j p (Y u) - r.exitRate j p (Z u)) ((a.R j:ℝ)^d)

end Orient.Swap.Jet
