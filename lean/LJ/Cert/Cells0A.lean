import LJ.Cert.Data
import LJCheck.Model

/-! Sign cells, side 0, group A. -/

namespace LJCert

theorem cells0A : LJCheck.cellChunk quadS refS 0 512
    ((List.range 15).map LJCheck.nodeNat) 120832 = true := by native_decide

end LJCert
