import Order.FarForce
import Order.ShortLists

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Mod
open Concrete FinVol

def nearEnergy (a : Params) (U : Correction) (x r : ℝ) (S : Finset ℕ) {M : ℕ} (X : Field M) :=
  pairs a x r X + partialLists a U x S X

lemma near_smooth {a : Params} {U : Correction} {x L r : ℝ} {S : Finset ℕ} {M : ℕ}
    (m : Margin a x) (reg : Regular a.η L U) :
    ContDiff ℝ 2 (nearEnergy a U x r S (M := M)) :=
  (pairs_smooth m _).add (partialLists_smooth m reg)

private lemma near_line {a : Params} {U : Correction} {x L : ℝ} {M : ℕ}
    (m : Margin a x) (reg : Regular a.η L U) (s : ℝ) (S : Finset ℕ)
    (i : Sites M) (d : Plane) (z : Vec (dim M)) :
    HasDerivAt (fun t : ℝ => nearEnergy a U x s S ((pack M).symm z + t • atom i d))
      (pairDrive a x (offsets s) ((pack M).symm z) (atom i d) +
        ∑ k ∈ S, ∑ j, siteForce a U x k d j i z) 0 := by
  unfold nearEnergy
  apply HasDerivAt.fun_add
  · rw [pairDrive, ← sum_div, sum_comm, sum_div]
    unfold pairs
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.div_const ?_ _
    refine HasDerivAt.fun_sum fun b hb => ?_
    have sm : ContDiff ℝ 2 (pair a (triPoint x b)) :=
      (pair_smooth m (tri_le ((offsets_iff _ _).mp hb).1 x)).of_le (by norm_num)
    simp only [relative_line]
    exact (Line.along (x := relative j ((pack M).symm z) b) sm.contDiffAt
      (relative j (atom i d) b)).first
  · unfold partialLists siteForce
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => ?_
    have sm : ContDiff ℝ 2 (item a U x k j) :=
      (correction_smooth m reg k j).of_le (by norm_num)
    exact (Line.along (x := (pack M).symm z) sm.contDiffAt (atom i d)).first

theorem split_force {a : Params} {U : Correction} {x c C t r : ℝ} {M : ℕ}
    (p : Valid a U x c C M) (top n : ℕ) (hr : r ≤ (M:ℝ)/4)
    (i : Sites M) (d : Plane) (z : Vec (dim M)) :
    let v := pack M (atom i d)
    fderiv ℝ (potential a U top x n t 0) z v =
      fderiv ℝ (nearEnergy a U x r (shortLevels a M r)) ((pack M).symm z) (atom i d) +
      wallDrive a n (nearWalls M top r) z v + 2*t*⟪v,z⟫ + farForce a U x top n r i d z := by
  intro v
  have wall : HasDerivAt (fun w : ℝ => active a n top ((pack M).symm (z+w • v)))
      (wallDrive a n (univ : Finset (Idx M top)) z v) 0 := by
    simp only [active_sum p.base, wallDrive]
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (Line.along (x := z) (fee_smooth n (wallOp a j)).contDiffAt v).first
  have path : (fun w : ℝ => potential a U top x n t 0 (z+w • v)) = fun w : ℝ =>
      nearEnergy a U x (M/4:ℝ) (levels a M) ((pack M).symm z + w • atom i d) +
      active a n top ((pack M).symm (z+w • v)) + t*‖z+w • v‖^2 := by
    simp only [potential, continued, smooth_split, nearEnergy, lists, partialLists,
      sub_zero, map_add, map_smul, v, ContinuousLinearEquiv.symm_apply_apply]
  have total := (Line.along (x := z) (p.smooth top n t 0).contDiffAt v).first
  rw [path] at total
  have drive := near_line p.margin p.reg.choose_spec (M := M)
  have full := ((drive (M/4:ℝ) (levels a M) i d z).add wall).add
    ((square_line z v).first.const_mul t)
  have near := (Line.along (x := (pack M).symm z)
    (near_smooth (r := r) (S := shortLevels a M r) p.margin p.reg.choose_spec).contDiffAt
    (atom i d)).first
  rw [total.unique full, near.unique (drive r (shortLevels a M r) i d z),
    real_inner_comm z v, ← mul_assoc t, mul_comm t 2]
  have sub : offsets r ⊆ offsets (M/4:ℝ) := by
    intro b hb
    obtain ⟨ne, le⟩ := (offsets_iff _ _).mp hb
    exact (offsets_iff _ _).mpr ⟨ne, le.trans hr⟩
  unfold farForce pairDrive wallDrive shortLevels
  rw [← sum_sdiff sub, ← sum_sdiff (subset_univ (nearWalls M top r)),
    ← sum_filter_add_sum_filter_not (levels a M) (fun k => (2:ℝ)^k < r)]
  simp only [not_lt, v]
  abel

end Orient.Vib.Mod
