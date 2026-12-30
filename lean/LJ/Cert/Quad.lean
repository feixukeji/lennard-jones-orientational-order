import LJ.Cert.Data
import LJCheck.Model

/-! Quadrature moments, sine product barrier and tail. -/

namespace LJCert

theorem quad_ok : LJCheck.checkQuad quadS = true := by native_decide
theorem p_ok : LJCheck.checkP quadS = true := by native_decide
theorem tail_ok : LJCheck.checkTail refS = true := by native_decide

end LJCert
