import SunHu.EvoRealize

/-! Alternative global-rigidity input specified by the phase average. -/
open LJ LJ.Local MeasureTheory Filter Real
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Evo
open Cloud

def phaseCost (p : Period) (D : ℝ) (s : ℕ) (X Y : Config) (z : Plane) :=
  ((changes (enlarged s D) (p.randomize X z) (p.randomize Y z)).card : ℝ)

def AverageGeometry {E : Type} [DecidableEq E] [MeasurableSpace E]
    (p : Period) (l q C D : ℝ) (s : ℕ) (v : E → Plane)
    (Q : Measure (Cloud E)) (bad : Set (Cloud E)) :=
  ∀ᵐ y ∂Q, ∀ X : Config,
    let Y := locations v y
    let L := ∫ z, defect l q s (p.randomize Y z) ∂p.uniform
    (y ∈ bad → L ≤ C*s^2) ∧
    (y ∉ bad → L ≤ C*((∫ z, strain l q (p.randomize X z) ∂p.uniform)*s^2 +
      (∫ z, phaseCost p D s X Y z ∂p.uniform)))

end SunHu.Evo

