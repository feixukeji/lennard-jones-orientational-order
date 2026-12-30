import Order.Frame
import Order.CoordAtom

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {D : Finset Lattice} {M : ℕ} (p : Frame D M)

theorem Frame.energy (u : Field M) :
    Swap.Str.mass₂ D (periodic u p.base) ≤ squares u ∧
    Swap.Str.gradient D (periodic u p.base) ≤ 6*Mod.edges u := by
  constructor
  · have eval (v : Lattice) : periodic u p.base v = u (p.atSite v) := reindex p.pos u p.base v
    simp only [Swap.Str.mass₂, eval, squares]
    rw [← sum_image p.inj (f := fun j => ‖u j‖^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  unfold Swap.Str.gradient Swap.Str.edges
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_product, sum_comm]
  refine le_trans (b := ∑ _j : Fin 6, Mod.edges u) (sum_le_sum fun j _ => ?_) (by simp)
  refine le_trans (le_of_eq ?_) (Mod.spoke_sum p.pos u j D p.atSite p.inj)
  refine sum_congr rfl fun v _ => ?_
  rw [periodic_comp, reindex p.pos u p.base v]
  rfl

theorem Frame.squares {u : Field M} (h : ∀ j, (∀ v ∈ D, p.atSite v ≠ j) → u j = 0) :
    Vib.squares u = ∑ j, (u (p.atSite (slot D j).1) (slot D j).2)^2 := by
  have restrict : Vib.squares u = ∑ v ∈ D, ‖u (p.atSite v)‖^2 := by
    rw [Vib.squares, ← sum_image p.inj (f := fun j => ‖u j‖^2)]
    symm
    refine sum_subset (subset_univ _) fun j _ hj => ?_
    have off : u j = 0 := h j fun v hv eq => hj (mem_image.mpr ⟨v, hv, eq⟩)
    simp [off]
  obtain ⟨e, he⟩ := slot_equiv D
  let G (s : ↥D × Fin 2) := (u (p.atSite s.1.val) s.2)^2
  rw [restrict]
  simp only [← he]
  change _ = ∑ j, G (e j)
  rw [Equiv.sum_comp, Fintype.sum_prod_type, ← sum_attach D]
  refine sum_congr rfl fun v _ => ?_
  simp only [G, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem Frame.coordinate (u : Field M) {v : Lattice} (hv : v ∈ D) :
    ∃ j, p.atSite (slot D j).1 = p.atSite v ∧
      ‖u (p.atSite v)‖^2 ≤ 2*(u (p.atSite (slot D j).1) (slot D j).2)^2 := by
  have large (x : Plane) : ∃ d : Fin 2, ‖x‖^2 ≤ 2 * (x d)^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    rcases le_total ((x 0)^2) ((x 1)^2) with h | h
    · exact ⟨1, by linarith only [h]⟩
    exact ⟨0, by linarith only [h]⟩
  obtain ⟨d, hd⟩ := large (u (p.atSite v))
  obtain ⟨e, he⟩ := slot_equiv D
  obtain ⟨j, hj⟩ := e.surjective (⟨v, hv⟩, d)
  refine ⟨j, ?_⟩
  rw [← he, hj]
  exact ⟨rfl, hd⟩

end Orient.Vib.Block
