import Order.GraphCore

noncomputable section
open LJ hiding phi
open Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

lemma reindex_phi (U : Correction) (k : ℕ) (r : ℝ) (X Y : Patch)
    (s : LatticeSymmetry) (h : ∀ v ∈ offsets r, X v = Y (s.σ v)) :
    phi U (offsets r) k X = phi U (offsets r) k Y := by
  refine (phi_on_list (Y := Y ∘ s.σ) h U k).trans ?_
  have reindex (t : ℝ) :
      insertion U (offsets r) t (Y ∘ s.σ) = insertion U (offsets r) t Y := by
    conv_rhs => rw [← s.offsets_image r]
    unfold insertion
    congr 1
    funext p
    unfold Concrete.average
    rw [powerset_image,sum_image (Finset.image_injective s.σ.injective).injOn]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_image s.σ.injective.injOn]
    have mem (i : Lattice) : s.σ i ∈ S.image s.σ ↔ i ∈ S := by
      simp only [mem_image,s.σ.injective.eq_iff,exists_eq_right]
    simp only [image_image,Function.comp_def,mem]
  simp only [phi,reindex]

end Orient.Vib.Pinned
