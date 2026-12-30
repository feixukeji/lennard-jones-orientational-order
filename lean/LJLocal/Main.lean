import LJLocal.Surface
import LJLocal.Temperature
import LJLocal.Infinite
import LJ.Certificate
import LJLocal.TorusGibbs

/-!
# Local order and positive temperature, given the certificate

Everything except `matchedOfGood` and `hardWall_exists` is conditional: on `AuxData` (equivalently
on `LJ.Certificate`), and for the Gibbs measures additionally on the quadratic contact premise.
-/

namespace LJ.Local

open LJ
open OAI.SharpPlanar (X)

/-! ### From `Certificate` -/

theorem localOrder_of_certificate (cert : Certificate) : LocalOrder :=
  localOrder_of_aux (auxData_of_certificate cert).some

theorem smallExcess_of_certificate (cert : Certificate) : SmallExcess :=
  smallExcess_of_aux (auxData_of_certificate cert).some

theorem groundStates_of_certificate (cert : Certificate) : GroundStates :=
  groundStates_of_aux (auxData_of_certificate cert).some

theorem surfaceEnergy_of_certificate (cert : Certificate) : SurfaceEnergy :=
  surfaceEnergy_of_aux (auxData_of_certificate cert).some

theorem infiniteConfigurations_of_certificate (cert : Certificate) : InfiniteConfigurations :=
  infiniteConfigurations_of_aux (auxData_of_certificate cert).some

/-- The quadratic contact premise, phrased for the exact solution of the interpolation system:
`w(s) = V - h ≥ κ (s - 1)²` near the first shell. -/
def CertificateQuad : Prop :=
  ∀ x1 x2 : X, sys (x1, x2) = rhs → ∃ κ τ : ℝ, 0 < κ ∧ 0 < τ ∧
    ∀ s, |s - 1| ≤ τ → κ * (s - 1) ^ 2 ≤ W s - prof 1 (data1 x1) (data2 x2) s

theorem hardWallGibbs_of_certificate (cert : Certificate) (hq : CertificateQuad) : HardWallGibbs := by
  obtain ⟨D, x1, x2, hx, hD⟩ := auxData_explicit cert
  obtain ⟨κ, τ, hκ, hτ, h⟩ := hq x1 x2 hx
  exact hardWallGibbs_of_aux D ⟨κ, τ, hκ, hτ, fun s hs => by rw [hD]; exact h s hs⟩

/-! ### Periodic boundary conditions -/

theorem localOrderPeriodic_of_certificate (cert : Certificate) : LocalOrderPeriodic :=
  localOrderPeriodic_of_aux (auxData_of_certificate cert).some

theorem periodicGibbs_of_certificate (cert : Certificate) (hq : CertificateQuad) :
    PeriodicGibbs := by
  obtain ⟨D, x1, x2, hx, hD⟩ := auxData_explicit cert
  obtain ⟨κ, τ, hκ, hτ, h⟩ := hq x1 x2 hx
  exact periodicGibbs_of_aux D ⟨κ, τ, hκ, hτ, fun s hs => by rw [hD]; exact h s hs⟩

/-! ### Sanity checks: the hypotheses of the statements are not vacuous -/

/-- Near-minimisers exist, so `GroundStates` is not vacuous. -/
theorem exists_near_minimiser (N : ℕ) :
    ∃ x : Fin N → Plane, Function.Injective x ∧ energy x ≤ minEnergy N + 1 := by
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (nonempty_config N)
    (show minEnergy N < minEnergy N + 1 by linarith)
  exact ⟨x, hx, h.le⟩

end LJ.Local
