import LJ.Cert.Data
import LJCheck.Model

/-! Sign cells, side 1, group A. -/

namespace LJCert

theorem cells1A : LJCheck.cellChunk quadS refS 1 16
    ((List.range 15).map LJCheck.nodeNat) 120832 = true := by native_decide

end LJCert
