import LJ.Certificate
import LJ.Periodic
import LJ.FiniteBlock

/-!
# The energy bound and periodic uniqueness, given the certificate

`Certificate` consists of the two numerical statements (invertibility of the interpolation
operator, and the sign conditions for the exact solution).  `Certificate.bijective` is further
reduced to a finite block in `LJ/FiniteBlock.lean`.
-/

namespace LJ

theorem energyBound_of_certificate (cert : Certificate) : EnergyBound :=
  energyBound_of_aux (auxData_of_certificate cert).some

theorem periodicUniqueness_of_certificate (cert : Certificate) : PeriodicUniqueness :=
  periodicUniqueness_of_aux (auxData_of_certificate cert).some

/-! ### The series in the definitions converge (no junk values of `tsum`) -/

theorem summable_zetaA2 {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun p : {p : ℤ × ℤ // p ≠ 0} => (‖triPoint 1 p.1‖ ^ (2 * k))⁻¹) := by
  simpa only [zetaA2_term] using summable_hex_inv_pow hk

theorem summable_eTri :
    Summable (fun p : {p : ℤ × ℤ // p ≠ 0} => V ‖triPoint aLJ p.1‖) := by
  simpa only [V_norm_triPoint] using summable_W

theorem summable_periodic_energy (C : PeriodicConfig) (i : Fin C.n) :
    Summable (fun X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i} => V (dist (C.pts i) X.1)) :=
  (pointsum C i).1

end LJ
