import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statement of Theorem 13.1 (spanning trees of finite pieces of the square lattice)

Only Mathlib is imported.  The proof is in `LJLow/ProofTrees.lean`.
-/

namespace LJ.LowStatement

open MeasureTheory

/-- The square lattice: `x ∼ y` if `|x - y|₁ = 1`. -/
def Z2 : SimpleGraph (ℤ × ℤ) where
  Adj x y := |x.1 - y.1| + |x.2 - y.2| = 1
  symm := ⟨fun x y h => by rwa [abs_sub_comm y.1, abs_sub_comm y.2]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The number of missing bonds `b(C)`. -/
noncomputable def missing (C : Finset (ℤ × ℤ)) : ℕ :=
  {p : (ℤ × ℤ) × (ℤ × ℤ) | p.1 ∈ C ∧ p.2 ∉ C ∧ Z2.Adj p.1 p.2}.ncard

/-- The number of spanning trees of a graph. -/
noncomputable def numTrees {V : Type*} (G : SimpleGraph V) : ℕ :=
  {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard

/-- `𝔥 = ∫_{[0,2π]²} log (4 - 2 cos k₁ - 2 cos k₂) dk / 4π²`. -/
noncomputable def entropyConst : ℝ :=
  (∫ k in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
    Real.log (4 - 2 * Real.cos k.1 - 2 * Real.cos k.2)) / (4 * Real.pi ^ 2)

/-- **Theorem 13.1.**  For every finite connected `C ⊆ ℤ²`
`b(C)/4 + 𝔥 - 1 ≤ 𝔥 |C| - log τ(C) ≤ b(C) log 4`. -/
def SpanningTrees : Prop :=
  ∀ C : Finset (ℤ × ℤ), (Z2.induce (C : Set (ℤ × ℤ))).Connected →
    (missing C : ℝ) / 4 + entropyConst - 1 ≤
        entropyConst * C.card - Real.log (numTrees (Z2.induce (C : Set (ℤ × ℤ)))) ∧
      entropyConst * C.card - Real.log (numTrees (Z2.induce (C : Set (ℤ × ℤ)))) ≤
        missing C * Real.log 4

end LJ.LowStatement
