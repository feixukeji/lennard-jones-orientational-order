import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[128/4096, 43008/4096]`. -/

namespace LJCert

theorem tauCells0 : LJCheck.tauChunk quadS refTS 128
    ((List.range' 0 5).map LJCheck.nodeNat) 43008 = true := by native_decide

end LJCert
