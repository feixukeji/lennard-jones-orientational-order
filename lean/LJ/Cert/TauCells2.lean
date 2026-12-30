import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[81920/4096, 120832/4096]`. -/

namespace LJCert

theorem tauCells2 : LJCheck.tauChunk quadS refTS 81920
    ((List.range' 10 5).map LJCheck.nodeNat) 120832 = true := by native_decide

end LJCert
