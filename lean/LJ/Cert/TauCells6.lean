import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[247808/4096, 288768/4096]`. -/

namespace LJCert

theorem tauCells6 : LJCheck.tauChunk quadS refTS 247808
    ((List.range' 30 5).map LJCheck.nodeNat) 288768 = true := by native_decide

end LJCert
