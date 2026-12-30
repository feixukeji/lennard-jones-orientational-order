import Order.PixelBasis

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Pinned

lemma pixel_field {M j : ℕ} (hj : j ≤ rootLevel M) (P : Patch) (v : Lattice)
    (hv : v ∈ square (patchSize M)) :
    pixelField M j P v = part M P j v := by
  have constant {u : Lattice} (hu : u ∈ cell (blockSize M j) v) :
      part M P j u = part M P j v := by
    cases j with
    | zero => exact on_cell (scale_pos M 0) P hu
    | succ j =>
      have dv : blockSize M (j+1) ∣ blockSize M j := by
        rw [scale_step hj]
        exact dvd_mul_left _ _
      have parent := cell_nested (scale_pos _ _) dv (scale_pos _ _) v hu
      rw [part,Pi.sub_apply,Pi.sub_apply,on_cell (scale_pos _ _) P hu,
        on_cell (scale_pos _ _) P parent]
  ext d
  let i : Pixel := (cell (blockSize M j) v,d)
  have hi : i ∈ pixels M j := mem_product.mpr ⟨mem_image_of_mem _ hv,mem_univ _⟩
  rw [pixelField,pixel_unique hv]
  change part M P j (pixelSite i) d = _
  rw [constant (pixel_inside hi).1]

lemma pixel_sum (M : ℕ) (P : Patch) (v : Lattice) (hv : v ∈ square (patchSize M)) :
    (∑ j ∈ range (rootLevel M+1), pixelField M j P) v = P v := by
  calc
    _ = (∑ j ∈ range (rootLevel M+1), part M P j) v := by
      rw [Finset.sum_apply,Finset.sum_apply]
      exact sum_congr rfl fun j hj => pixel_field (Nat.le_of_lt_succ (mem_range.mp hj)) P v hv
    _ = P v := by
      rw [expansion P le_rfl,show blockSize M (rootLevel M) = 1 by simp [blockSize],one]

lemma signed_pixel_bound (M j : ℕ) (σ : Signs (pixels M j).card)
    (v : Lattice) (hv : v ∈ square (patchSize M)) :
    ‖signedPixel M j σ v‖ ≤ 2 := by
  let S := pixels M j
  let x (i : Pixel) := if h : i ∈ S then signValue σ (S.equivFin ⟨i,h⟩) else 0
  have coeff (k : Fin S.card) : x (point S k) = signValue σ k := by
    simp only [x,dite_eq_left (point_mem S k)]
    change signValue σ (S.equivFin (S.equivFin.symm k)) = _
    rw [Equiv.apply_symm_apply]
  have coord (d : Fin 2) : signedPixel M j σ v d = x (cell (blockSize M j) v,d) := by
    rw [signedPixel,← pixel_unique hv j d x,Finset.sum_apply,Finset.sum_apply]
    let f : Plane →L[ℝ] ℝ := EuclideanSpace.proj d
    change f (∑ k : Fin S.card, (signValue σ k • pixelAxis (point S k)) v) =
      f (∑ i ∈ S, (x i • pixelAxis i) v)
    rw [map_sum,map_sum,← sum_point S (fun i => f ((x i • pixelAxis i) v))]
    simp_rw [coeff]
  have unit (d : Fin 2) : (signedPixel M j σ v d)^2 = 1 := by
    have hi : (cell (blockSize M j) v,d) ∈ S :=
      mem_product.mpr ⟨mem_image_of_mem _ hv,mem_univ _⟩
    simp only [coord,x,dite_eq_left hi,sign_sq]
  apply le_of_sq_le_sq _ (by norm_num)
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,unit,Fin.sum_univ_two]
  norm_num

end Orient.Vib.Block
