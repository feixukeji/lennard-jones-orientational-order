import Order.RootEntries
import Order.PatchLine

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete Orient.Vib.Mod

def rootG (U : Correction) (V : Finset Lattice) (z v : Patch) (S : Finset Lattice) :=
  ∑ j ∈ V, ∑ d, v j d * rootFirst U z j d S

def rootH (U : Correction) (V : Finset Lattice) (z v : Patch) (S : Finset Lattice) :=
  ∑ j ∈ V, ∑ d, ∑ k ∈ V, ∑ b, v j d * v k b * rootSecond U z j d k b S

theorem root_line {η L : ℝ} {U : Correction} {S V : Finset Lattice}
    {z v : Patch} (h : Regular η L U) (sep : Apart η z (insert 0 V))
    (hz : z 0 = 0) (hv : v 0 = 0) (hV : 0 ∉ V) (sub : S ⊆ V) :
    Line (fun t : ℝ => rootDiff U (z+t • v) S) (rootG U V z v S) (rootH U V z v S) := by
  have onV (T : Finset Lattice) (ht : T ⊆ insert 0 V) :
      Line (fun t : ℝ => listed U (z + t • v) T)
        (∑ i ∈ V, ∑ d, v i d * firstAt U z T i d)
        (∑ i ∈ V, ∑ d, ∑ j ∈ V, ∑ b, v i d * v j b * secondAt U z T i d j b) := by
    have extend (f : Lattice → ℝ) (zero : f 0 = 0) (off : ∀ i ∉ T, f i = 0) :
        ∑ i ∈ T, f i = ∑ i ∈ V, f i := by
      rw [sum_subset ht (fun i _ hi => off i hi), sum_insert hV, zero, zero_add]
    have inner (i : Lattice) (d : Fin 2) :
        (∑ j ∈ T, ∑ b, v i d * v j b * secondAt U z T i d j b) =
          ∑ j ∈ V, ∑ b, v i d * v j b * secondAt U z T i d j b := by
      refine extend _ (by simp [hv]) fun j hj => ?_
      simp [fun b => secondAt_off U z T i d j b (.inr hj)]
    have apart : Apart η z T := fun i hi j hj => sep i (ht hi) j (ht hj)
    convert listed_line h apart v using 1
    · symm
      refine extend _ (by simp [hv]) fun i hi => ?_
      simp [fun d => firstAt_off U z T i d hi]
    · simp_rw [inner]
      symm
      refine extend _ (by simp [hv]) fun i hi => ?_
      simp [fun d j b => secondAt_off U z T i d j b (.inl hi)]
  have fixed (t : ℝ) : (z + t • v) 0 = 0 := by simp [hz, hv]
  simp_rw [rootDiff_eq (fixed _)]
  simpa only [rootG, rootH, rootFirst, rootSecond, mul_sub, sum_sub_distrib] using
    (onV (insert 0 S) (insert_subset_insert 0 sub)).sub (onV S (sub.trans (subset_insert _ _)))

end Orient.Vib
