import Order.SelectCut
import Order.CollarBounds

noncomputable section
open LJ Finset Real
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem finish_charts {a : Params} {U : Correction} {x c C B t : ℝ} {M L p : ℕ}
    (v : Mod.Valid a U x c C L) (w : Mod.Valid a U x c C M) (hm : 16 ≤ M) (le : M ≤ L)
    (ht : startMass M ≤ t) (pt : 0 < t) (top n : ℕ) (hb : traceFactor c ≤ B)
    (hc : 1 ≤ B*c) (many : 12 ≤ p) (size : (M:ℝ)^2 ≤ growth^p)
    (eq : collar M 0 = square (patchSize M)) (half : ∀ j, 2*margin M j ≤ patchSize M)
    (inc : ∀ j < p, collar M j ⊆ collar M (j+1))
    (step : ∀ j < p, ∀ {N : ℕ} (f : Lattice → Fin N) (s : Fin N ↪ Sites L)
      (b : Fin N ↪ Sites M) (i : Sites L) (k : Sites M),
      Covers (collar M (j+1)) f s i → Covers (collar M (j+1)) f b k →
      Nonempty (Layer (v.chart top n pt (Mod.embed s)) (w.chart top n pt (Mod.embed b))
        B M (√(2*t)) j (region (collar M j) f) (region (collar M (j+1)) f))) :
    ChartsAt (regularBase a U top x n (M := L)) (regularBase a U top x n (M := M)) t B := by
  let D := collar M p
  have sub (j : ℕ) (hj : j ≤ p) : collar M j ⊆ D := by
    induction hj using Nat.decreasingInduction with
    | self => exact Finset.Subset.refl _
    | of_succ j hj ih => exact (inc j hj).trans ih
  have inner : square (patchSize M) ⊆ D := by rw [← eq]; exact sub 0 (Nat.zero_le _)
  have ne : D.Nonempty := (patch_nonempty M).mono inner
  have room : patchSize M + 2*margin M p ≤ M := by
    have := (scale_bounds hm).1
    have := half p
    omega
  have mp : 0 < M := by omega
  have lp := mp.trans_le le
  let i : Sites L := (⟨0,lp⟩,⟨0,lp⟩)
  let k : Sites M := (⟨0,mp⟩,⟨0,mp⟩)
  let f := number D ne
  let s := placement lp (enlarged_fits (room.trans le)) i
  let b := placement mp (enlarged_fits room) k
  have hs : Covers D f s i := covers lp _ i ne
  have hb' : Covers D f b k := covers mp _ k ne
  have large : 6 ≤ B := (by norm_num : (6:ℝ) ≤ 65536).trans
    ((traceFactor_large w.forms.lo).trans hb)
  have one : 1 ≤ B := by linarith
  have edges : ((Swap.Str.edges D).card:ℝ) ≤ B*M^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right large (sq_nonneg (M:ℝ)))
    exact_mod_cast collar_edges hm (half p)
  have count : (D.card:ℝ) ≤ B*M^2 := by
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg (M:ℝ)) one)
    exact_mod_cast collar_count hm (half p)
  let S := fun j => region (collar M j) f
  -- Transport the resolution and its identity together to the first box.
  have init : ∃ R : Resolution (v.chart top n pt (Mod.embed s))
      (w.chart top n pt (Mod.embed b)) (S 0) B M (√(2*t)),
      Mod.Resolves (chartSite (square (patchSize M)) f) R.band R.levels := by
    rw [show S 0 = region (square (patchSize M)) f from congrArg (fun T => region T f) eq]
    exact ⟨resolution v w hm le ht pt top n (hs.mono inner) (hb'.mono inner) hb,
      resolution_identity M f⟩
  obtain ⟨R,identity⟩ := init
  refine Mod.chartsAt v w mp ht pt s b one hc hs.adjacent hb'.adjacent edges count
    many size S rfl ?_ R (card_pos.mpr (patch_nonempty M)) identity
  exact fun j hj => step j hj f s b i k (hs.mono (sub _ hj)) (hb'.mono (sub _ hj))

end Orient.Vib.Block
