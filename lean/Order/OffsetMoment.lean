import Order.BlockDifference
import Order.OffsetPatch
import Order.HighMoment

noncomputable section
open LJ Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod
open Concrete Cpl FinVol

theorem offset_moment {B c : ℝ} (hb : 1 ≤ B) (hc : 0 < c) :
    ∃ K > 0, ∀ {M k : ℕ} {a : Params} {U : Correction} {x C t : ℝ},
      Valid a U x c C M → 8*B*2^k ≤ M → 0 < t →
      ∀ (n top : ℕ) (i : Sites M) (v : Lattice), v ∈ insert 0 (offsets (B*2^k)) →
      ∀ j : Fin 2, Budget (measure (regularBase a U top x n) t)
        (fun z => (relative i ((pack M).symm z) v j)^32) (K*((k:ℝ)+1)^32) := by
  let l := Nat.clog 2 ⌈3*B⌉₊
  let D := 4096 * 6 * ((l : ℝ) + 1)^2 / c
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨K, hK, moment⟩ := even_moment hD
  refine ⟨K, hK, ?_⟩
  intro M k a U x C t p hm ht n top i v hv j
  have pos : 0 < M := Nat.zero_lt_of_lt i.1.isLt
  obtain ⟨fit, b, y, hy, w, hw, diff⟩ := Block.offset_patch hb hm i v hv
  have scale : ((l + k : ℕ) : ℝ) + 1 ≤ ((l : ℝ) + 1) * ((k : ℝ) + 1) := by
    rw [Nat.cast_add]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) k)]
  have estimate (u : Field M) :
      ‖relative i u v‖^2 ≤ D * ((k : ℝ) + 1)^2 * (c * edges u) := by
    rw [diff u]
    refine (Block.point_difference (l+k) (Block.blockField b u) hy hw).trans ?_
    have grad := (Block.field_bounds pos fit b u).2
    calc
      _ ≤ 4096 * (((l : ℝ) + 1) * ((k : ℝ) + 1))^2 * (6 * edges u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale 2)
          (by norm_num)) grad (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by unfold D; field_simp
  let site := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sites M => Plane)
  let L := (site (translation pos v i) - site i).comp (pack M).symm.toContinuousLinearMap
  let A := coord L j
  have eval (z : Vec (dim M)) : A z = relative i ((pack M).symm z) v j := by
    rw [relative, reindex pos]
    rfl
  simp_rw [← eval]
  refine moment (p.energy top n ht 0) (p.gibbs top n ht 0) A ((k : ℝ) + 1)
    (by positivity) ?_ ?_
  · intro z y
    rw [eval, ← sq_abs]
    have coord_le := PiLp.norm_apply_le (relative i ((pack M).symm y) v) j
    refine (pow_le_pow_left₀ (norm_nonneg _) coord_le 2).trans ((estimate _).trans ?_)
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (p.lower top n t 0 z y)) (by positivity)
  · simpa only [InnerProductSpace.toDual_symm_apply] using
      Mod.mean (p.homogeneous top n) ht ((InnerProductSpace.toDual ℝ (Vec (dim M))).symm A)

end Orient.Vib.Mod
