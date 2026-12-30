import Order.GraphIncidence
import Order.ListMoments

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {m : ℕ} {a : Params}

lemma operator_congr (a : Params) (i : TestIndex b m) {u v : InputVec b}
    (h : ∀ j, i ∈ G.incident j m → (flatten b).symm u j = (flatten b).symm v j) :
    G.operator a i u = G.operator a i v := by
  let s := G.root i.1
  have same (w : Lattice) (hw : w ∈ Concrete.box (4*2^i.2.1.val)) :
      G.components false ((flatten b).symm u) (move G.frame w s) =
      G.components false ((flatten b).symm v) (move G.frame w s) := by
    unfold components
    apply congrArg (G.axes false (move G.frame w s))
    by_cases active : (move G.frame w s).1 ∈ G.ext.active
    · obtain ⟨j, _, hj⟩ := mem_image.mp active
      rw [← hj, G.at_map, G.at_map]
      apply h j
      simp only [incident, nearRoots, mem_filter, mem_univ, true_and]
      exact ⟨w, hw, hj.symm⟩
    rw [G.at_pin _ _ active, G.at_pin _ _ active]
  have base := same 0 (mem_filter.mp (Rec.Fibre.zero_mem (4*2^i.2.1.val))).1
  rw [move_zero] at base
  have agree (w : Lattice) (hw : w ∈ Concrete.box (4*2^i.2.1.val)) :
      G.diff false ((flatten b).symm u) s w = G.diff false ((flatten b).symm v) s w := by
    rw [G.diff_eq, G.diff_eq, same w hw, base]
  exact congrArg (fun Y => (√(2^i.2.1.val)/(a.b*√a.β)) • fourCoords Y)
    (Mod.tests_congr (List.get_mem _ i.2.2) agree)

lemma unit_operator (hb : 0 < a.b) (ht : 0 < a.β) (hβ : 768 ≤ a.b^2*a.β)
    (i : TestIndex b m) (chart : G.chartAt (G.root i.1) (8*2^i.2.1.val))
    {v : InputVec b} (hv : ‖v‖ ≤ 1) :
    ‖G.operator a i v‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  refine (G.contrast_dual hb ht false chart i.2.2 ((flatten b).symm v)).trans ?_
  rw [one_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  linarith only [G.gradient_mass false v, pow_le_pow_left₀ (norm_nonneg _) hv 2, hβ]

end Orient.Vib.Pinned.Net
