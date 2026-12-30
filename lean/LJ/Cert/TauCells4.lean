import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[161792/4096, 204800/4096]`. -/

namespace LJCert

theorem tauCells4 : LJCheck.tauChunk quadS refTS 161792
    ((List.range' 20 5).map LJCheck.nodeNat) 204800 = true := by native_decide

end LJCert
