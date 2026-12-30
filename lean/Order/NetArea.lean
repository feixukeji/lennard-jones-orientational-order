import Order.FreeArea
import Order.AngleSum

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma net_area (hl : 0 < l) (hq : a.analytic ≤ 1/100) (buf : 2 ≤ a.buffer)
    (ok : Buffered a p b y l) (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (θ : G.Angles) :
    |radialTotal G.fans θ - 3*(covered p l a.analytic (b.placed p y) b.K - b.free)| ≤
      2*spokeError G.fans θ + 6*b.fixed := by
  let I : Finset G.Sites := G.ext.activeᶜ ×ˢ univ
  have cost : (∑ s ∈ I, (G.fans.alpha θ s ^ 2 + G.fans.gamma θ s ^ 2)) ≤
      spokeError G.fans θ := by
    rw [← G.fans.square_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have count : (∑ _s ∈ I, (1:ℝ)) ≤ 6*b.fixed := by
    unfold I
    rw [sum_const,nsmul_eq_mul,mul_one,card_product,card_univ,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr G.inactive_count) (by norm_num)
  have inactive : |∑ s ∈ I, G.fans.alpha θ s| ≤ spokeError G.fans θ + 6*b.fixed := by
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (add_le_add cost count))
    rw [← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [← sq_abs (G.fans.alpha θ s)]
    linarith only [sq_nonneg (|G.fans.alpha θ s|-1/2),sq_nonneg (G.fans.gamma θ s)]
  unfold I at inactive
  rw [sum_product] at inactive
  rw [radialTotal,← sum_add_sum_compl G.ext.active,add_comm,add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add inactive
    (G.free_area hl hq buf ok card fixed θ)).trans_eq (by ring))

end Orient.Vib.Pinned.Net
