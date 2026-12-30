import Order.RotationEstimate
import Order.AxisMean

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma inactive_count : G.ext.activeᶜ.card ≤ b.fixed := by
  have size := Fintype.card_le_of_injective G.label G.label_injective
  simp only [Record.Label, Fintype.card_sum, Fintype.card_fin] at size
  rw [card_compl, Fintype.card_fin, Extension.active, card_image_of_injective _ G.ext.map.injective,
    card_univ, Fintype.card_fin]
  exact Nat.sub_le_iff_le_add.mpr size

lemma depth_mass (hl : 0 < l) (pin : b.K.Nonempty) :
    (∑ s, ((1+G.distance s)^2)⁻¹) ≤ 6*b.depth p l y := by
  let w (i : Fin G.ext.layout.free) := ((1+G.distance (i,0))^2)⁻¹
  have inactive : ∑ i ∈ G.ext.activeᶜ, w i ≤ (b.fixed:ℝ) := by
    refine (sum_le_card_nsmul _ w 1 (fun i _ => ?_)).trans ?_
    · exact inv_le_one_of_one_le₀ (one_le_pow₀
        (le_add_of_nonneg_right (G.depth_range hl pin (i,0)).1))
    rw [nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr G.inactive_count
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin G.ext.layout.free, ∑ _ : Fin 6, w i) ≤ _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← sum_add_sum_compl G.ext.active, add_comm, Record.depth]
  refine add_le_add inactive (le_of_eq ?_)
  rw [Extension.active, sum_image G.ext.map.injective.injOn]
  simp only [w, distance, G.ext.positions, depth]

lemma angle_sum (hl : 0 < l) (pin : b.K.Nonempty) (θ : G.Angles) :
    (∑ s, |G.fans.rotation θ s|) ≤ G.totalTwist θ + 6*b.depth p l y := by
  have weighted (a x : ℝ) (ha : 0 < a) : |x| ≤ a*x^2 + a⁻¹ := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add, mul_inv_cancel₀ ha.ne', ← sq_abs x]
    linarith only [sq_nonneg (a*|x|-1/2)]
  refine le_trans ?_ (add_le_add le_rfl (G.depth_mass hl pin))
  rw [totalTwist, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have pos := add_pos_of_pos_of_nonneg zero_lt_one (G.depth_range hl pin s).1
  have dist : G.distance s ≤ G.edgeDepth s := le_max_left _ _
  have weight := pow_le_pow_left₀ pos.le (add_le_add le_rfl dist) 2
  exact (weighted _ _ (pow_pos pos 2)).trans
    (add_le_add (mul_le_mul_of_nonneg_right weight (sq_nonneg _)) le_rfl)

end Orient.Vib.Pinned.Net
