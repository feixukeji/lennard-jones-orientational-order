import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[288768/4096, 327680/4096]`. -/

namespace LJCert

theorem tauCells7 : LJCheck.tauChunk quadS refTS 288768
    ((List.range' 35 5).map LJCheck.nodeNat) 327680 = true := by native_decide

end LJCert
