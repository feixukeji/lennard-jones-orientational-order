import Order.BulkOffset

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    (G : Net b p y l q)

lemma deep_count (hl : 0 < l) (pin : b.K.Nonempty) {D : ℝ} (hd : 0 ≤ D)
    (I : Finset G.Sites) (all : ∀ s, D ≤ G.distance s → s ∈ I) :
    (Iᶜ.card:ℝ) ≤ 6*(1+D)^2*b.depth p l y := by
  have cost : (∑ _s ∈ Iᶜ, ((1+D)^2)⁻¹) ≤ 6*b.depth p l y := by
    refine le_trans ?_ (G.depth_mass hl pin)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Iᶜ)
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun s hs => ?_
    have low : G.distance s < D := lt_of_not_ge fun h => mem_compl.mp hs (all s h)
    have pos := add_pos_of_pos_of_nonneg zero_lt_one (G.depth_range hl pin s).1
    exact inv_anti₀ (pow_pos pos 2) (pow_le_pow_left₀ pos.le (add_le_add le_rfl low.le) 2)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at cost
  exact cost.trans_eq (mul_right_comm _ _ _)

lemma all_core (hl : 0 < l) (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (card : (b.placed p y).card = b.fixed+b.free) {B : ℝ} (hb : 0 < B) (k : ℕ)
    (s : G.Sites) (deep : 200*(B*2^k) ≤ G.distance s) : s ∈ G.core B k := by
  have pos : 0 < G.distance s := lt_of_lt_of_le (by positivity) deep
  obtain ⟨i,_,eq⟩ := mem_image.mp (G.positive_active hl fixed card s pos)
  refine mem_product.mpr ⟨mem_image.mpr ⟨i,?_,eq⟩,mem_univ _⟩
  apply mem_compl.mpr
  intro near
  obtain ⟨z,hz,close⟩ := (mem_filter.mp near).2
  rw [distance,← eq,G.ext.positions,depth,le_div_iff₀ hl,
    show 200*(B*2^k)*l = listDepth B l*2^k by unfold listDepth; ring] at deep
  exact close.not_ge (deep.trans (ciInf_le (Finite.bddBelow_range _) (⟨z,hz⟩ : ↥b.K)))

end Orient.Vib.Pinned.Net
