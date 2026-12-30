import Order.WedgeAxis

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete Wedge

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

private lemma six_directions {f : Fin 6 → ℝ} {E : ℝ} (h : ∀ k, f k ≤ 2*E) :
    ∑ k, f k ≤ 12*E := by
  refine (sum_le_sum (s := univ) (fun k _ => h k)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem sum_patchEnergy (phys : Bool) (u : b.Space) (I : Finset G.Sites)
    (N : ℕ) (flat : ∀ s ∈ I, FlatAt G.frame (N+1) s) :
    ∑ s ∈ I, patchEnergy (G.diff phys u s) N ≤
      (ball N).card * (12 * G.gradient phys u) := by
  unfold patchEnergy
  rw [sum_comm]
  refine le_trans (b := ∑ _v ∈ ball N, 12*G.gradient phys u) ?_
    (by rw [sum_const, nsmul_eq_mul])
  refine sum_le_sum fun v hv => ?_
  unfold patchCost
  rw [sum_comm]
  refine six_directions fun k => ?_
  rw [← G.stride_energy phys u k]
  conv_rhs => rw [← Equiv.sum_comp (move G.frame v)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun s hs => ?_
  have step := (flat s hs v (v+eu k) ((Rec.Fibre.in_ball.mp hv).trans (Nat.le_succ N))
    (Rec.Fibre.in_ball.mp (Rec.Fibre.step_mem hv k))).1
  rw [add_sub_cancel_left, stride_single] at step
  rw [G.diff_eq, G.diff_eq, step, sub_sub_sub_cancel_right]

theorem single_patchEnergy (phys : Bool) (u : b.Space)
    {N : ℕ} {s : G.Sites} (h : G.chartAt s (N+1)) :
    patchEnergy (G.diff phys u s) N ≤ 12 * G.gradient phys u := by
  unfold patchEnergy patchCost
  rw [sum_comm]
  refine six_directions fun k => ?_
  exact G.chart_sum phys h (I := ball N) id k (Set.injOn_id _)
    (fun _ hv => ⟨(Rec.Fibre.in_ball.mp hv).trans (Nat.le_succ N),
      Rec.Fibre.in_ball.mp (Rec.Fibre.step_mem hv k)⟩) u

end Orient.Vib.Pinned.Net
