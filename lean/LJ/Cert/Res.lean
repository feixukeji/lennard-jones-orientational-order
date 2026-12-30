import LJ.Cert.Data
import LJCheck.Model

/-! Residuals at the nodes and the dual origin. -/

namespace LJCert

theorem res_ok : LJCheck.checkRes quadS refS = true := by native_decide
theorem origin_ok : LJCheck.originCheck quadS refS = true := by native_decide

end LJCert
