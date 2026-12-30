import Order.PatchOverlap

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {s : G.Sites} {k L : ℕ}

lemma chart_discrepancy (op : G.openAt (G.originAt k s) (wideSide k))
    (i : Vib.Sites L) (hL : 0 < L) {w : Lattice} (hw : w ∈ Block.square (16^k))
    (z : Sample (b.free*2) (Mod.dim L)) {N : ℕ} (short : N ≤ 16^k)
    {v : Lattice} (hv : hex v ≤ N) :
    let j := translation hL (inset k+w) i
    ‖G.naturalRead (move G.frame w s) z.1 v - relative j ((Mod.pack L).symm z.2) v‖^2 ≤
      localGap (G.patchGap (G.originAt k s) i z) (inset k+w) N := by
  intro j
  have start := G.wide_step op hw (show hex (0:Lattice) ≤ 4*16^k from Nat.zero_le _)
  rw [move_zero,add_zero] at start
  have stop := G.wide_step op hw (hv.trans (short.trans (by omega)))
  have shift (u : Field L) :
      relative j u v = periodic u i (inset k+w+v) - periodic u i (inset k+w) := by
    unfold relative j
    rw [← FinVol.shifted]
    simp only [FinVol.reindex hL,FinVol.move,Function.comp_apply,translation,← Crystal.shift,
      add_comm v]
  rw [G.natural_read,G.diff_eq,stop,start,shift,sub_sub_sub_comm]
  exact localGap_bound (G.patchGap (G.originAt k s) i z) (inset k+w) hv

lemma gap_continuous (s : G.Sites) (i : Vib.Sites L) (x : Lattice) (N : ℕ) :
    Continuous (fun z => localGap (G.patchGap s i z) x N) := by
  have hL : 0 < L := (Nat.zero_le _).trans_lt i.1.isLt
  have coord (v : Lattice) : Continuous (fun z => G.patchGap s i z v) := by
    simp only [patchGap,Pi.sub_apply,readPatch,components,FinVol.reindex hL]
    unfold lift
    split <;> fun_prop
  unfold localGap Wedge.patchEnergy Wedge.patchCost
  exact continuous_const.mul (continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun j _ =>
    ((coord (x+(v+Local.eu j))).sub (coord (x+v))).norm.pow 2)

end Orient.Vib.Pinned.Net
