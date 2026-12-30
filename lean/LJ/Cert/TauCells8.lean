import LJ.Cert.DataT
import LJCheck.Tau

/-! One-parameter family of profiles: sign cells on `[327680/4096, 366592/4096]`. -/

namespace LJCert

theorem tauCells8 : LJCheck.tauChunk quadS refTS 327680
    ((List.range' 40 5).map LJCheck.nodeNat) 366592 = true := by native_decide

end LJCert
