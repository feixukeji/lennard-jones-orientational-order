import LJ.Main
import LJ.Num.Assemble
import LJ.Cert.Quad
import LJ.Cert.Block
import LJ.Cert.Res
import LJ.Cert.Cells0A
import LJ.Cert.Cells0B
import LJ.Cert.Cells0C
import LJ.Cert.Cells1A
import LJ.Cert.Cells1B
import LJ.Cert.Cells1C

/-!
# The unconditional theorems

Two-dimensional Lennard-Jones crystallization: the sharp energy bound and uniqueness of the
periodic minimiser.  The numerical certificate is checked with `native_decide`.
-/

namespace LJ

/-- The numerical certificate, verified by the checkers of `LJCheck/`. -/
theorem certificate : Certificate :=
  LJCheck.certificate_of_checks LJCert.quadS LJCert.refS LJCert.invS LJCert.quad_ok
    LJCert.block_ok LJCert.res_ok LJCert.origin_ok LJCert.p_ok LJCert.tail_ok
    ⟨LJCert.cells0A, LJCert.cells0B, LJCert.cells0C⟩
    ⟨LJCert.cells1A, LJCert.cells1B, LJCert.cells1C⟩

theorem energyBound : EnergyBound := energyBound_of_certificate certificate

theorem periodicUniqueness : PeriodicUniqueness := periodicUniqueness_of_certificate certificate

end LJ
