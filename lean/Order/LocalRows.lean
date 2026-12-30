import Order.CollarWalls

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Mod
open FinVol Cpl

variable {m M k : ℕ} {a : Params} {s : ℝ} {ζ : Fin m → ℝ}
    {r : Fin m → Sites M}

lemma restricted_impact {ι : Type} {S : Finset ι}
    (h : Twice r) (hs : 0 ≤ s) (n : ℕ) (x : Vec (dim M))
    (g : ι → Idx M k) (inj : Set.InjOn g ↑S) (hw : ∀ j ∈ S, Oscillation s ζ r (g j))
    (Y : ι → Fin m → Vec 4) (hy : ∀ j ∈ S, ∀ i, Y j i ≠ 0 → g j ∈ incident (r i) k)
    (i : Fin m) :
    ∑ j ∈ S, strength a n (g j) x * impact ζ i (Y j) ≤
      162*s*localRows a n (S.image g) (r i) x := by
  let T := S.filter fun j => Y j i ≠ 0
  have sub : T ⊆ S := filter_subset _ _
  have inside : T.image g ⊆ incident (r i) k ∩ S.image g := by
    refine image_subset_iff.mpr fun j hj => ?_
    obtain ⟨mem,ne⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨hy j mem i ne, mem_image_of_mem g mem⟩
  rw [← sum_subset sub (by
    intro j hj out
    have zero : Y j i = 0 := by
      by_contra ne
      exact out (mem_filter.mpr ⟨hj,ne⟩)
    simp [impact, zero]), localRows, mul_sum]
  refine sum_le_sum_of_injOn g (inj.mono (Finset.coe_subset.mpr sub)) inside ?_ ?_
  · intro j hj
    have mem := sub hj
    exact (mul_le_mul_of_nonneg_left (impact_bound h _ hs (hw j mem) (hy j mem) i)
      (strength_nn _ _ _ _)).trans_eq (by ring)
  · exact fun _ _ _ => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (strength_nn _ _ _ _))

theorem restricted_rows {ι : Type} {S : Finset ι}
    (hr : Twice r) (hs : 0 ≤ s) (n : ℕ)
    (x y : Vec (dim M)) (g : ι → Idx M k)
    (hg : Set.InjOn g ↑S) (wg : ∀ j ∈ S, Oscillation s ζ r (g j))
    (Y : ι → Fin m → Vec 4) (hu : ∀ j ∈ S, ∀ i, ‖Y j i‖ ≤ 1)
    (hy : ∀ j ∈ S, ∀ i, Y j i ≠ 0 → g j ∈ incident (r i) k)
    (i : Fin m) :
    rows (fun u v => ∑ j ∈ S, wallMatrix n (wallOp a (g j) x) (wallOp a (g j) y)
      (Y j) u v) ζ i ≤
      s*(90720*(localRows a n (S.image g) (r i) x + multiplierAt a n k 4 (r i) y)) := by
  have left := restricted_impact (a := a) hr hs n x g hg wg Y hy i
  have right := weighted_impact (a := a) hr hs n y g hg wg Y hy i
  refine (sum_rows S (fun j => wallMatrix n (wallOp a (g j) x) (wallOp a (g j) y) (Y j))
    ζ i).trans ((sum_le_sum fun j hj => wall_row n _ _ _ (hu j hj) ζ i).trans ?_)
  simp_rw [mul_assoc (560:ℝ), add_mul, ← mul_sum, sum_add_distrib]
  unfold strength at left right
  linarith only [left, right]

end Orient.Vib.Mod
