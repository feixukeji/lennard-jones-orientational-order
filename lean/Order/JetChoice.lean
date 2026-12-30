import Order.StarJets
import Orient.Swap.Loc.Embedding

/-! A chart is specified even at a zero of one of its smooth tests. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

def chartTerm (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel)
    (A : Cloud) (o : Bool) (F : Patch) :=
  if o then centreTerm a l j p ν.2.1 A ν.2.2 ν.1 ν.1 F else refillTerm a l j p ν A F

def carry (p : Period) (I : Finset Lattice) (u : Map) (F : Patch) : Patch :=
  fun i => if i ∈ I then liftMotion p u (F i) else 0

def live (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud)
    (o : Bool) (F : Patch) :=
  F ∈ completions a j p ν A o ∧ chartTerm a l j p ν A o F ≠ 0

lemma weight_eq (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel)
    (A : Cloud) (o : Bool) :
    weight a l j p ν A o =
      max 0 (∑' F : completions a j p ν A o, chartTerm a l j p ν A o F.val) := by
  cases o <;> rfl

lemma live_exists {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {ν : Channel}
    {A : Cloud} {o : Bool} (pos : 0 < weight a l j p ν A o) :
    ∃ F, live a l j p ν A o F := by
  by_contra! no
  have zero (F : completions a j p ν A o) : chartTerm a l j p ν A o F.val = 0 :=
    Classical.byContradiction fun h => no F.val ⟨F.property,h⟩
  rw [weight_eq,tsum_congr zero,tsum_zero,max_self] at pos
  exact pos.false

end Orient.Swap.Jet
