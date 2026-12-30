import Order.AngleSum

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma stride_angle (hl : 0 < l) (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (pin : b.K.Nonempty) (θ : G.Angles) (k : Fin 6) :
    (∑ s, ‖Fans.direction θ (stride G.frame k s) - Fans.direction θ s‖) ≤
      2*G.totalTwist θ + 24*b.depth p l y := by
  let D (s : G.Sites) := ‖Fans.direction θ (stride G.frame 0 s) - Fans.direction θ s‖
  have turn (s : G.Sites) :
      ‖Fans.direction θ (stride G.frame k s) - Fans.direction θ s‖ =
        D (adjust G.ext.layout k s) := by
    have shift : adjust G.ext.layout k (stride G.frame k s) =
        stride G.frame 0 (adjust G.ext.layout k s) := by
      simpa only [add_zero] using (stride_turn G.frame k 0 s).symm
    rw [← (symmetry k false).Q.norm_map, map_sub, ← direction_add, ← direction_add, shift]
  have unit (s : G.Sites) : ‖Fans.direction θ s‖ = 1 := by
    simp [Fans.direction, Rigid.unit_norm]
  have each (s : G.Sites) : D s ≤ 2*|G.fans.rotation θ s| +
      (if s.1 ∈ G.ext.activeᶜ then 2 else 0) := by
    by_cases hi : s.1 ∈ G.ext.active
    · obtain ⟨v, hv⟩ := G.active_step hl buf ok s.1 hi s.2
      obtain ⟨j, opp⟩ := G.fans.interior s (G.fans.back s).1 v hv
      have step : Fans.direction θ (stride G.frame 0 s) =
          rotP (G.fans.rotation θ s) (Fans.direction θ s) := by
        rw [G.next_direction, G.fans.back_eq G.frame.labels opp,
          G.fans.rotate_direction θ G.frame.labels opp]
      unfold D
      rw [step, ite_eq_right (fun h => mem_compl.mp h hi), add_zero]
      exact (turn_bound _ _).trans_eq (by rw [unit, mul_one])
    rw [ite_eq_left (mem_compl.mpr hi)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    unfold D
    exact (norm_sub_le _ _).trans_eq (by rw [unit, unit]; norm_num)
  have extra : (∑ s : G.Sites, if s.1 ∈ G.ext.activeᶜ then (2:ℝ) else 0) ≤
      12*b.depth p l y := by
    have count : (G.ext.activeᶜ.card:ℝ) ≤ b.depth p l y :=
      (Nat.cast_le.mpr G.inactive_count).trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => by positivity))
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin G.ext.layout.free, ∑ _ : Fin 6, if i ∈ G.ext.activeᶜ then (2:ℝ) else 0) ≤ _
    rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    linarith only [count]
  simp_rw [turn]
  rw [Equiv.sum_comp (adjust G.ext.layout k) D]
  refine (sum_le_sum fun s _ => each s).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith only [G.angle_sum hl pin θ, extra]

end Orient.Vib.Pinned.Net
