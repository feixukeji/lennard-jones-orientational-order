import Order.SmallLists
import Orient.Thin.Leaf

noncomputable section
open LJ Finset
namespace Orient.Vib.Mod
open Concrete FinVol

theorem row_forest {M : ℕ} (hm : 0 < M) :
    ∃ f : Sites M → Sites M,
      Thin.Cluster.Exit f (univ.filter (fun i => f i ≠ i)) ∧
      (univ.filter fun i => f i = i).card = M ∧
      ∀ u : Field M, (∑ i, ‖u i-u (f i)‖^2) ≤ edges u := by
  let f (i : Sites M) : Sites M :=
    if h : i.1.val + 1 < M then (⟨i.1.val + 1, h⟩, i.2) else i
  refine ⟨f, ?_, ?_, ?_⟩
  · intro S sub ne
    obtain ⟨i, hi, maximal⟩ := S.exists_max_image (fun j => j.1.val) ne
    refine ⟨i, hi, fun hfi => ?_⟩
    by_cases h : i.1.val + 1 < M
    · have le := maximal (f i) hfi
      simp [f, h] at le
    exact (mem_filter.mp (sub hi)).2 (by simp [f, h])
  · let last : Fin M := ⟨M - 1, by omega⟩
    have roots : (univ.filter fun i => f i = i) = {last} ×ˢ (univ : Finset (Fin M)) := by
      ext ⟨i, j⟩
      by_cases h : i.val + 1 < M <;> simp [f, h, last, Fin.ext_iff] <;> omega
    rw [roots, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
  intro u
  unfold edges orbit
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine sum_le_sum fun i _ => ?_
  by_cases h : i.1.val + 1 < M
  · have eq : periodic u i e = u (f i) := by
      simp only [periodic, dite_eq_left hm, e, f, dite_eq_left h, add_zero]
      apply congrArg u
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;>
        rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
    rw [eq, norm_sub_rev]
  rw [show f i = i by simp [f, h], sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end Orient.Vib.Mod
