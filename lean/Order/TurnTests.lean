import Order.GraphLongList
import Orient.Rec.Fibre.Tests

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete

lemma test_isometry (Q : Plane ≃ₗᵢ[ℝ] Plane) {m : ℕ} (X : Patch)
    {F : Patch → Plane × Plane} (h : F ∈ tests m) :
    F (Q ∘ X) = (Q (F X).1,Q (F X).2) := by
  have cell_map (Y : Patch) (v : Lattice) :
      cell (Q ∘ Y) v = (Q (cell Y v).1, Q (cell Y v).2) := by
    apply Prod.ext <;>
      simp only [cell, columns, Function.comp_apply, Prod.smul_fst, Prod.smul_snd,
        map_smul, map_add, map_sub]
  have grad_map (Y : Patch) (s : ℕ) (v : Lattice) :
      grad (Q ∘ Y) s v = (Q (grad Y s v).1, Q (grad Y s v).2) := by
    apply Prod.ext <;>
      simp only [grad, cell_map, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum,
        map_smul, map_sum]
  simp only [tests, List.mem_flatMap, List.mem_append, List.mem_map] at h
  obtain ⟨k,_,b,_,g⟩ := h
  rcases g with ⟨v,_,rfl⟩ | g
  · apply Prod.ext <;>
      simp only [Function.comp_assoc, grad_map, Prod.fst_sub, Prod.snd_sub, map_sub]
  split at g
  · obtain rfl := List.mem_singleton.mp g
    apply Prod.ext <;>
      simp only [columns, Function.comp_apply, Prod.fst_sub, Prod.snd_sub, map_smul, map_sub]
  contradiction

lemma contrast_perm (Q : Plane ≃ₗᵢ[ℝ] Plane) {m : ℕ} (hm : 1 ≤ m)
    (X Y : Patch) (a : Fin 6) (z : Plane)
    (h : ∀ v ∈ ball (4*m), Q (X v) = Y (turn a false v)+z) :
    ((tests m).map (fun F => frob (F X))).Perm ((tests m).map (fun F => frob (F Y))) := by
  have same : (tests m).map (fun F => frob (F X)) =
      (tests m).map (fun F => frob (F (Q ∘ X))) := by
    refine List.map_congr_left fun F hF => ?_
    rw [test_isometry Q X hF]
    simp only [frob, Q.norm_map]
  rw [same]
  have perm := Rec.Fibre.tests_perm (X := Q ∘ X) (Y := Y) (z := z) hm a h
  simpa only [List.map_map, Function.comp_def] using perm.map frob

end Orient.Vib
