import LJ.Cert.Data
import LJCheck.Model

/-! Sign cells, side 1, group C. -/

namespace LJCert

theorem cells1C : LJCheck.cellChunk quadS refS 1 247808
    ((List.range' 30 15).map LJCheck.nodeNat) 366592 = true := by native_decide

end LJCert
