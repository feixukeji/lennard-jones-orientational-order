import Order.AngleSum

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma missing_steps (hl : 0 < l) (hi : l ≤ 1) (buf : 2 ≤ a.buffer)
    (ok : Buffered a p b y l) :
    (∑ s, ‖vector G.fans s - G.fans.step s‖) ≤ 12*b.fixed := by
  have active (i) (h : i ∈ G.ext.active) :
      (∑ k : Fin 6, ‖vector G.fans (i,k) - G.fans.step (i,k)‖) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    obtain ⟨v,hv⟩ := G.active_step hl buf ok i h k
    obtain ⟨j,opp⟩ := G.fans.interior (i,k) (G.fans.back (i,k)).1 v hv
    rw [vector,G.fans.back_eq G.frame.labels opp,ite_eq_left opp,sub_self,norm_zero]
  have bound (s : G.Sites) : ‖vector G.fans s - G.fans.step s‖ ≤ 2 := by
    unfold vector
    split
    · simp
    rw [zero_sub,norm_neg]
    exact ((G.fans s.1).spoke s.2).2.trans (by linarith only [hi])
  rw [Fintype.sum_prod_type,← sum_add_sum_compl G.ext.active,sum_eq_zero active,zero_add]
  refine (sum_le_sum fun i _ => sum_le_sum fun k _ => bound (i,k)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [show (G.ext.activeᶜ.card:ℝ) ≤ b.fixed from Nat.cast_le.mpr G.inactive_count]

end Orient.Vib.Pinned.Net
