import Order.ChartSpin

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Wedge

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {N : ℕ} {I : Finset G.Sites}

lemma weighted_step (hl : 0 < l) (pin : b.K.Nonempty) (a : G.Angles)
    (chart : ∀ s ∈ I, G.chartAt s (N+1)) (deep : ∀ s ∈ I, 4*N ≤ G.distance s)
    {v : Lattice} (hv : v ∈ ball N) (i : Fin 6) :
    (∑ s ∈ I, (1+G.distance s)^2 * ‖G.columnsAt a s (v+eu i)-G.columnsAt a s v‖^2) ≤
      16*G.totalTwist a := by
  let e := (move G.frame v).trans (adjust G.ext.layout i)
  have len : (hex v:ℝ) ≤ N := by exact_mod_cast Rec.Fibre.in_ball.mp hv
  rw [totalTwist,mul_sum]
  refine sum_le_sum_of_injOn e e.injective.injOn (subset_univ _) ?_
    (fun _ _ _ => by positivity)
  intro s hs
  have dist : G.distance (move G.frame v s) ≤ G.edgeDepth (e s) := by
    change G.distance (e s) ≤ _
    exact le_max_left _ _
  have weight : 1+G.distance s ≤ 2*(1+G.edgeDepth (e s)) := by
    linarith only [dist,(abs_le.mp (G.distance_gap hl pin s v)).1,len,deep s hs]
  have nn := add_nonneg zero_le_one (G.depth_range hl pin s).1
  have step : ‖G.columnsAt a s (v+eu i)-G.columnsAt a s v‖^2 ≤
      4*G.fans.rotation a (e s)^2 := G.column_step a (chart s hs) hv i
  exact (mul_le_mul (pow_le_pow_left₀ nn weight 2) step (sq_nonneg _) (sq_nonneg _)).trans_eq
    (by ring)

lemma angle_patch (hl : 0 < l) (pin : b.K.Nonempty) (a : G.Angles)
    (chart : ∀ s ∈ I, G.chartAt s (N+1)) (deep : ∀ s ∈ I, 4*N ≤ G.distance s) :
    (∑ s ∈ I, (1+G.distance s)^2 * patchEnergy (G.columnsAt a s) N) ≤
      (ball N).card * (96*G.totalTwist a) := by
  simp only [patchEnergy,patchCost,mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _v ∈ ball N, 96*G.totalTwist a) ?_ (by rw [sum_const,nsmul_eq_mul])
  refine sum_le_sum fun v hv => ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ => G.weighted_step hl pin a chart deep hv i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Orient.Vib.Pinned.Net
