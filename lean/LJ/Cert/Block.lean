import LJ.Cert.Data
import LJCheck.Model

/-! The finite block. -/

namespace LJCert

theorem block_ok : LJCheck.checkBlock quadS invS = true := by native_decide

end LJCert
