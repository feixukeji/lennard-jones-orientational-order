import Order.LinearFibre

/-! Indicators of the two component directions on each dyadic cell.
Signed sums of the indicators are bounded pointwise independently
of the number of cells. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Block
open Concrete Pinned

abbrev Pixel := Finset Lattice × Fin 2

def pixels (M j : ℕ) : Finset Pixel :=
  tiles (patchSize M) (blockSize M j) ×ˢ univ

def pixelAxis (i : Pixel) : Patch := fun v =>
  if v ∈ i.1 then EuclideanSpace.single i.2 1 else 0

def pixelSite (i : Pixel) : Lattice := if h : i.1.Nonempty then h.choose else 0

def pixelValue (M j : ℕ) (P : Patch) (i : Pixel) :=
  part M P j (pixelSite i) i.2

def pixelField (M j : ℕ) (P : Patch) : Patch :=
  ∑ i ∈ pixels M j, pixelValue M j P i • pixelAxis i

def signedPixel (M j : ℕ) (σ : Signs (pixels M j).card) : Patch :=
  ∑ i, signValue σ i • pixelAxis (point (pixels M j) i)

variable {M j : ℕ} {i : Pixel} {v : Lattice}

lemma pixel_inside (h : i ∈ pixels M j) :
    pixelSite i ∈ i.1 ∧ i.1 ⊆ square (patchSize M) := by
  obtain ⟨u,hu,eq⟩ := mem_image.mp (mem_product.mp h).1
  have pos : i.1.Nonempty := ⟨u,eq ▸ own (scale_pos _ _) u⟩
  rw [pixelSite,dite_eq_left pos]
  exact ⟨pos.choose_spec,eq ▸ inside (scale_pos _ _) (scale_div M j) hu⟩

lemma pixel_in (h : i ∈ pixels M j) : pixelSite i ∈ square (patchSize M) :=
  (pixel_inside h).2 (pixel_inside h).1

lemma pixel_component (h : i ∈ pixels M j) (hv : v ∈ i.1) :
    cell (blockSize M j) v = i.1 := by
  obtain ⟨u,_,eq⟩ := mem_image.mp (mem_product.mp h).1
  exact (cell_eq (scale_pos _ _) (show v ∈ cell (blockSize M j) u by rwa [eq])).trans eq

lemma pixel_unique (hv : v ∈ square (patchSize M)) (M' : ℕ) (d : Fin 2) (x : Pixel → ℝ) :
    (∑ i ∈ pixels M M', x i • pixelAxis i) v d = x (cell (blockSize M M') v,d) := by
  let i := (cell (blockSize M M') v,d)
  have hi : i ∈ pixels M M' := mem_product.mpr ⟨mem_image_of_mem _ hv,mem_univ _⟩
  rw [Finset.sum_apply]
  let f : Plane →L[ℝ] ℝ := EuclideanSpace.proj d
  change f (∑ j ∈ pixels M M', (x j • pixelAxis j) v) = _
  rw [map_sum, sum_eq_single_of_mem i hi]
  · simp [pixelAxis,i,f,own (scale_pos M M') v]
  intro k hk ne
  by_cases m : v ∈ k.1
  · have h : k.2 ≠ d := fun e => ne (Prod.ext (pixel_component hk m).symm e)
    simp [pixelAxis,f,m,Ne.symm h]
  simp [pixelAxis,f,m]

def pixelRate (M j : ℕ) : ℝ := if j = 0 then (patchSize M:ℝ)^2 else 1

def pixelWeight (M j : ℕ) : ℝ :=
  if j = 0 then (patchSize M:ℝ)^2 else (patchSize M:ℝ)*16^j

lemma pixelRate_pos (M j : ℕ) : 0 < pixelRate M j := by
  have := size_pos M
  unfold pixelRate
  split <;> positivity

lemma pixelWeight_pos (M j : ℕ) : 0 < pixelWeight M j := by
  have := size_pos M
  unfold pixelWeight
  split <;> positivity

end Orient.Vib.Block
