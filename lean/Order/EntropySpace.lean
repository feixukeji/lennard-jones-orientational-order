import Order.Transport
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace Orient.Swap

variable {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]

/-- Entropy with respect to the product of strip volume and a reference
law for the other variables, which may include discrete counts. -/
def jointEntropy {d : ℕ} (ρ : Measure A) (L : Measure (Vec d × A)) (H : ℝ) : Prop :=
  L ≪ volume.prod ρ ∧ Integrable (llr L (volume.prod ρ)) L ∧
    H = -∫ x, llr L (volume.prod ρ) x ∂L

def attachLaw (μ : Measure X) (ρ : Measure A) (f : X × A → ℝ≥0∞) :=
  (μ.prod ρ).withDensity f

def attachPair (J : Measure (X × X)) (ρ : Measure A) (σ : Measure B)
    (f : X × A → ℝ≥0∞) (g : X × B → ℝ≥0∞) :=
  (J.prod (ρ.prod σ)).withDensity fun z => f (z.1.1,z.2.1) * g (z.1.2,z.2.2)

def stripOutput {C : Type} (F : X × X → X) (a : A × B → C) (z : (X × X) × A × B) :=
  (F z.1, a z.2)

end Orient.Swap
