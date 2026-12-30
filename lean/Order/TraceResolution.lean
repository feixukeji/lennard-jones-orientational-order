import Order.TraceBands
import Order.LevelCosts

/-! Construct a common resolution of the normalized point variance.
The smaller square determines every direction on both sides. -/
noncomputable section
open LJ Finset Real
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {L M N d e : ℕ} {a : Params} {U : Correction} {x c C t B : ℝ}

lemma square_levels (hm : 16 ≤ M) (ht : startMass M ≤ t) (hb : 65536 ≤ B)
    (f : Lattice → Fin N) (P : Law d (N*2)) (Q : Law e (N*2)) {j : ℕ}
    (hj : j < rootLevel M+1) (z : Sample d e) :
    Cpl.energy P Q (levels M f j).dir z ≤
      B * FinVol.cost (2^j) (Cpl.factor M (√(2*t))) *
        (region (square (patchSize M)) f).total P Q M (√(2*t)) z := by
  have mp : 0 < M := by omega
  have hp := (Mod.large_mass mp ht).1
  have g := square_cost hm hp (Nat.le_of_lt_succ hj) (field f (gap P Q z))
  dsimp only at g
  simp only [Cpl.energy,← gap_eval,level_mass]
  rw [← box_totals _ _ _ _ _ hp] at g
  have pos := Box.total_nn (U := P) (V := Q) (S := region (square (patchSize M)) f)
    (m := √(2*t)) (by positivity : 0 < (M:ℝ)) z
  exact g.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by unfold FinVol.cost; positivity)) pos)

def resolution (p : Mod.Valid a U x c C L) (q : Mod.Valid a U x c C M)
    (hm : 16 ≤ M) (le : M ≤ L) (ht : startMass M ≤ t) (pt : 0 < t) (k n : ℕ)
    {f : Lattice → Fin N} {r : Fin N ↪ Sites L} {s : Fin N ↪ Sites M}
    {i : Sites L} {l : Sites M} (hr : Covers (square (patchSize M)) f r i)
    (hs : Covers (square (patchSize M)) f s l) (hb : traceFactor c ≤ B) :
    Resolution (p.chart k n pt (Mod.embed r)) (q.chart k n pt (Mod.embed s))
      (region (square (patchSize M)) f) B M (√(2*t)) where
  levels := rootLevel M+1
  band := levels M f
  size j hj := ((scale_bounds hm).2.2 j (Nat.le_of_lt_succ hj)).1
  left := dual_levels p hm le ht pt k n hr hb
  right := dual_levels q hm le_rfl ht pt k n hs hb
  square _ hj z := square_levels hm ht ((traceFactor_large p.forms.lo).trans hb) f _ _ hj z

end Orient.Vib.Block
