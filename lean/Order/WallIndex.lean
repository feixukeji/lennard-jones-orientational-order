import Order.MatchGraph

noncomputable section
open Finset
open scoped Classical
namespace Orient.Vib.Pinned

lemma list_equiv_sum {α ι : Type} (L : List α) (I : Finset ι) (f : ι → α)
    (equal : ∀ F : α → ℕ, (L.map F).sum = ∑ i ∈ I, F (f i)) :
    ∃ e : Fin L.length ≃ ↥I, ∀ i, L.get i = f (e i).val := by
  have indexed (F : α → ℕ) : (L.map F).sum = ∑ i : Fin L.length, F (L.get i) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum ((congrArg (List.map F) (List.ofFn_get L)).symm.trans List.map_ofFn)
  let g (j : ↥I) := f j.val
  have count (x : α) : Fintype.card {i : Fin L.length // L.get i = x} =
      Fintype.card {j : ↥I // g j = x} := by
    have h := equal (fun a => if a = x then 1 else 0)
    rw [indexed, ← sum_attach I, attach_eq_univ] at h
    simpa only [Fintype.card_subtype, sum_boole, Nat.cast_id, g] using h
  let matchAt (x : α) : {i : Fin L.length // L.get i = x} ≃ {j : ↥I // g j = x} :=
    Fintype.equivOfCardEq (count x)
  refine ⟨((Equiv.sigmaFiberEquiv L.get).symm.trans (Equiv.sigmaCongrRight matchAt)).trans
    (Equiv.sigmaFiberEquiv g), fun i => ?_⟩
  exact (matchAt (L.get i) ⟨i, rfl⟩).property.symm

end Orient.Vib.Pinned
