import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[120832/4096, 161792/4096]`. -/

namespace LJCert

theorem tauCells3 : LJCheck.tauChunk quadS refTS 120832
    ((List.range' 15 5).map LJCheck.nodeNat) 161792 = true := by native_decide

end LJCert
