import Order.Collar

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem slice_sum {M N a : ℕ} (h : 2*a ≤ patchSize M)
    (f : Lattice → Fin N) (L : Read N) (j : ℕ) :
    (∑ i, (L (sliceDir M a f j i))^2) ≤
      ∑ b ∈ corners a, Swap.Str.mass₂ (square (patchSize M)) (part M (field (shifted f b) L) j) := by
  let D := enlarged (patchSize M) a
  let loc (v : Lattice) := (corner (patchSize M) a v, v - corner (patchSize M) a v)
  let G (p : Lattice × Lattice) := part M (field (shifted f p.1) L) j p.2
  have recover : Function.LeftInverse (fun p : Lattice × Lattice => p.2 + p.1) loc :=
    fun v => sub_add_cancel _ _
  calc
    _ = ∑ v ∈ D, ‖G (loc v)‖^2 := by
      let F (i : Fin D.card × Fin 2) := (G (loc (point D i.1)) i.2)^2
      simp only [sliceDir, slot, read_direction]
      change (∑ i : Fin (D.card*2), F (finProdFinEquiv.symm i)) = _
      rw [Equiv.sum_comp, Fintype.sum_prod_type]
      simp only [F, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact sum_point D (fun v => ∑ d, (G (loc v) d)^2)
    _ ≤ ∑ p ∈ corners a ×ˢ square (patchSize M), ‖G p‖^2 :=
      sum_le_sum_of_injOn loc recover.injective.injOn
        (image_subset_iff.mpr fun v hv =>
          mem_product.mpr ⟨corner_mem (patchSize M) a v, covers_point h hv⟩)
        (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    _ = _ := sum_product _ _ (fun p => ‖G p‖^2)

theorem shift_bound {n N a : ℕ} (f : Lattice → Fin N) (L : Read N) {b : Lattice}
    (hb : b ∈ corners a) :
    Swap.Str.mass₂ (square n) (field (shifted f b) L) ≤
      Swap.Str.mass₂ (enlarged n a) (field f L) ∧
    Swap.Str.gradient (square n) (field (shifted f b) L) ≤
      Swap.Str.gradient (enlarged n a) (field f L) := by
  have shift (v : Lattice) : field (shifted f b) L v = field f L (b + v) := rfl
  constructor
  · unfold Swap.Str.mass₂
    exact sum_le_sum_of_injOn (fun v => b + v) (fun _ _ _ _ e => add_left_cancel e)
      (image_subset_iff.mpr fun _ hv => covers_box hb hv) (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
  let move (e : Lattice × Fin 6) := (b + e.1, e.2)
  have inj : Function.Injective move := by
    intro e d eq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
    exact Prod.ext (add_left_cancel h₁) h₂
  have sub : (Swap.Str.edges (square n)).image move ⊆ Swap.Str.edges (enlarged n a) := by
    refine image_subset_iff.mpr fun e he => ?_
    obtain ⟨m, endpt⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_product.mpr ⟨covers_box hb (mem_product.mp m).1, mem_univ _⟩, ?_⟩
    change b + e.1 + eu e.2 ∈ enlarged n a
    rw [add_assoc]
    exact covers_box hb endpt
  unfold Swap.Str.gradient
  refine sum_le_sum_of_injOn move inj.injOn sub ?_ (fun _ _ _ => sq_nonneg _)
  intro e _
  simp only [shift, move, add_assoc, le_refl]

end Orient.Vib.Block
