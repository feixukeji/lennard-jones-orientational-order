import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[204800/4096, 247808/4096]`. -/

namespace LJCert

theorem tauCells5 : LJCheck.tauChunk quadS refTS 204800
    ((List.range' 25 5).map LJCheck.nodeNat) 247808 = true := by native_decide

end LJCert
