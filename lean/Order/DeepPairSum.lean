import Order.PairSlots

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma pair_patch_sum (hl : 0 < l) (hi : l ≤ 1) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (θ : G.Angles) {v : Lattice} (hv : v ≠ 0) (I : Finset G.Sites)
    (deep : ∀ s ∈ I, G.pairDeep s v) :
    (∑ s ∈ I, G.patchBill θ s (hex v)) ≤ 20000*‖pt v‖^3 * G.rotationCost θ := by
  have one : 1 ≤ ‖pt v‖ := Mod.tri_le hv 1
  have len := route_length v
  have chart (s) (hs : s ∈ I) : G.chartAt s (3*hex v+1) := by
    apply G.chart_of_room hl hq tc fixed pin (r := 10*‖pt v‖) (by linarith only [one])
    · push_cast
      linarith only [one,len]
    intro z hz
    have bound : G.distance s ≤ sepDist p (G.ext.layout.lift s.1) z / l :=
      div_le_div_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) (⟨z,hz⟩ : ↥b.K)) hl.le
    have depth : 500*‖pt v‖ ≤ G.distance s := deep s hs
    apply (le_div_iff₀ hl).mp
    linarith only [depth,bound]
  refine (G.sum_patchBill hl hi pin θ chart (fun s hs => G.deep_length (deep s hs))).trans ?_
  have factor : patchFactor (hex v) ≤ 160*‖pt v‖ := by
    unfold patchFactor
    linarith only [one,len,log_le_sub_one_of_pos (by positivity : 0 < 1+3*(hex v:ℝ))]
  have count : ((ball (3*hex v)).card:ℝ) ≤ (9*‖pt v‖)^2 := by
    refine (ball_card _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    push_cast
    linarith only [one,len]
  refine mul_le_mul_of_nonneg_right ?_ (G.rotationCost_nn θ)
  refine (mul_le_mul factor count (Nat.cast_nonneg _) (by positivity)).trans ?_
  linarith only [show 0 ≤ ‖pt v‖^3 by positivity]

end Orient.Vib.Pinned.Net
