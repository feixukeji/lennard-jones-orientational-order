import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[43008/4096, 81920/4096]`. -/

namespace LJCert

theorem tauCells1 : LJCheck.tauChunk quadS refTS 43008
    ((List.range' 5 5).map LJCheck.nodeNat) 81920 = true := by native_decide

end LJCert
