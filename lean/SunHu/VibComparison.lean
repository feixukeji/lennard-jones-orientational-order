import SunHu.Pressure

/-! Thermodynamic form of the comparison (4.8). H and field stand for
the entropy and the integrated physical log weight, respectively. -/
open Real
noncomputable section
namespace SunHu.Vib

def comparison (F : ℝ → ℝ) (ℓ β Emean N k AF H field error : ℝ) :=
  H + field ≤ -β*Emean+(N-k)*(F ℓ-log β)+ℓ*deriv F ℓ/2*(AF-(N-k))+error

end SunHu.Vib

