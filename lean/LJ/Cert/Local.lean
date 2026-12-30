import LJ.Cert.Data
import LJCheck.Local

/-! The local constants (N1), (N2) for the `(12,6)` potential. -/

namespace LJCert

theorem local_ok : LJCheck.localCheck quadS refS = true := by native_decide

end LJCert
