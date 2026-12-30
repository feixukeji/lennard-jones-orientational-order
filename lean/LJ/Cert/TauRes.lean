import LJ.Cert.DataT
import LJCheck.TauRes

/-! One-parameter family of profiles: residuals of the fundamental solutions, tail, `[0, 1/32]`. -/

namespace LJCert

theorem tauRes_ok : LJCheck.tauRes quadS refTS = true := by native_decide
theorem tauTail_ok : LJCheck.tauTailOk refTS = true := by native_decide
theorem tauOrigin_ok : LJCheck.tauOrigin quadS refTS = true := by native_decide

end LJCert
