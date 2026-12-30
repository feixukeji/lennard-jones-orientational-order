import SunHu.EvoRecovery

/-! Construction of a Trial satisfying (9.1) and the enlarged-window
comparison from genuine stages. -/
open LJ LJ.Local MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo
open Cloud

variable {E Z : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]
    [MeasurableEq E] {a : Constants} {β A : ℝ} {n s : ℕ} {W : Window}
    {v : E → Plane} {P : Measure Config} {l q : ℝ}

/-- The geometric part left to the terminal chart. -/
def EndGeometry (p : Period) (l q β C D : ℝ) (s : ℕ) (v : E → Plane)
    (Q : Measure (Cloud E)) (bad : Set (Cloud E)) :=
  ∀ᵐ y ∂Q, ∀ z : Plane, ∀ X : Config,
    let Y := p.randomize (locations v y) z
    (y ∈ bad → Count s Y ≤ C*s^2) ∧
    (y ∉ bad → Aligned l q s Y
      (recovery l q β C s X (changes (enlarged s D) X Y)))

def Result (a : Constants) (P : Measure Config) (l q β : ℝ) (n s : ℕ) (T : Trial) :=
  Measurable T.before ∧ T.law.map T.before = P ∧
  T.Controls l q s (a.C*s^2) ∧ a.Exceptional β n T ∧ a.Charge β n s T ∧
  T.strain ≤ a.C*(((∫ X, strain l q X ∂P) + (log β/β)^2)*s^2 + T.spent)

end SunHu.Evo

