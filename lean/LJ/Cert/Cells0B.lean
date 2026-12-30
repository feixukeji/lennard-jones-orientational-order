import LJ.Cert.Data
import LJCheck.Model

/-! Sign cells, side 0, group B. -/

namespace LJCert

theorem cells0B : LJCheck.cellChunk quadS refS 0 120832
    ((List.range' 15 15).map LJCheck.nodeNat) 247808 = true := by native_decide

end LJCert
