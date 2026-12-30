import Order.Collar

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M N a : ℕ}

private lemma sum_direction (M : ℕ) (f : Lattice → Fin N) (v : Lattice) (d : Fin 2) (k : ℕ) :
    (∑ l ∈ range (k+1), direction M f l v d) = averageAxis f (blockSize M k) v d := by
  induction k with
  | zero => simp [direction, blockSize, patchSize]
  | succ k ih => rw [sum_range_succ, ih, direction, add_sub_cancel]

theorem expand_coord (f : Lattice → Fin N) (i : Fin ((enlarged (patchSize M) a).card*2)) :
    coord (enlarged (patchSize M) a) f i =
      ∑ l ∈ range (rootLevel M+1), sliceDir M a f l i := by
  let u := slot (enlarged (patchSize M) a) i
  let b := corner (patchSize M) a u.1
  have single (v : Lattice) : cell 1 v = {v} := by
    ext w
    simp [cell_iff (by decide : 0 < 1), Prod.ext_iff]
  change Mod.axis (f u.1) u.2 =
    ∑ l ∈ range (rootLevel M+1), direction M (shifted f b) l (u.1-b) u.2
  rw [sum_direction, show blockSize M (rootLevel M) = 1 by simp [blockSize]]
  simp [averageAxis, single, shifted]

theorem slice_dual {L : ℕ} {A : Params} {U : Correction} {x c C t : ℝ}
    (p : Mod.Valid A U x c C L) (hm : 16 ≤ M) (le : M ≤ L) (h : 2*a ≤ patchSize M)
    (ht : startMass M ≤ t) (pt : 0 < t) (k n : ℕ)
    {f : Lattice → Fin N} {r : Fin N ↪ Sites L} {i : Sites L}
    (cover : Covers (enlarged (patchSize M) a) f r i)
    {B : ℝ} (hb : traceFactor c ≤ B) (l) (hl : l < rootLevel M+1)
    (j : Fin ((enlarged (patchSize M) a).card*2)) :
    (p.chart k n pt (Mod.embed r)).dual B (sliceDir M a f l j) := by
  intro z w
  let u := slot (enlarged (patchSize M) a) j
  let b := corner (patchSize M) a u.1
  let P := field (shifted f b) (evaluate (Mod.embed r) w)
  have hp : 0 < L := by omega
  have cov := cover.shift (corner_mem (patchSize M) a u.1) hp
  have inside : u.1-b ∈ square (patchSize M) := covers_point h (slot_mem _ j)
  have bound := point_cost p hm le ht (Nat.le_of_lt_succ hl) (translation hp b i) k n w z P
    (cov.evaluate_field w) inside
  change ⟪Mod.embed r (direction M (shifted f b) l (u.1-b) u.2), w⟫^2 ≤
    B * Mod.D₂ (Mod.potential A U k x n t 0) z w w
  rw [← evaluate_apply, read_direction]
  have comp := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (part M P l (u.1-b)) u.2) 2
  rw [Real.norm_eq_abs, sq_abs] at comp
  have cp := p.forms.lo
  have nn : 0 ≤ Mod.D₂ (Mod.potential A U k x n t 0) z w w :=
    (add_nonneg (mul_nonneg cp.le (Mod.edges_nn _)) (by positivity)).trans (p.lower k n t 0 z w)
  refine comp.trans (bound.trans (mul_le_mul_of_nonneg_right ?_ nn))
  have base : 0 ≤ 262144+6144/c := by positivity
  exact (mul_le_of_le_one_right base (min_le_left _ _)).trans
    ((le_mul_of_one_le_left base (by norm_num : (1:ℝ) ≤ 2)).trans hb)

end Orient.Vib.Block
