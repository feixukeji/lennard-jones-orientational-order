import Order.PairTotal
import Order.PairMoment

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C t : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {V : Finset Lattice}

lemma routed_moment (hl : 0 < l) (hi : l ≤ 1) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (R : ℝ) (nz : 0 ∉ V) :
    Budget (probability (P.energy t)) (G.routedCost θ R V)
      ((8+4040*pointConstant)/c * (1000000000 * fourthSum V * (G.rotationCost θ + b.fixed))) := by
  have := pointConstant_pos
  have total := Budget.sum (s := V) fun v hv =>
    (Budget.sum (s := G.pairRoots R v) fun s _ =>
      G.pair_moment hl low hq tc buf ok card pin fixed θ bound hc hC P ht s
        (ne_of_mem_of_not_mem hv nz)).mul (by positivity : 0 ≤ (‖pt v‖^8)⁻¹)
  refine total.mono (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
    (G.weigh_cost hl hi hq tc card fixed pin θ R nz) (by positivity)))
  rw [weigh,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum,mul_left_comm]

lemma routed_trace (hl : 0 < l) (hi : l ≤ 1) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    (hc : 0 < c) (ht : 0 < t) {d : ℕ} (E : InputVec b ≃ₗ[ℝ] Vec d)
    (basis : ∀ z, ‖E z‖^2 = G.physicalCost (G.toFrames θ) c t z) (R : ℝ) (nz : 0 ∉ V) :
    (∑ i, G.routedTilt θ R V (testDir E i)) ≤
      (8080*pointConstant/c * (1000000000 * fourthSum V * (G.rotationCost θ + b.fixed))) := by
  have := pointConstant_pos
  have each (v) (hv : v ∈ V) (s : G.Sites) :
      (∑ i, ‖G.shiftRead θ s (testDir E i) v‖^2) ≤
        8080*pointConstant/c * G.pairCharge θ s v := by
    let A := 2020*pointConstant * G.pairCharge θ s v
    have ha : 0 ≤ A := mul_nonneg (by positivity) (G.pairCharge_nn ..)
    have dual (z : InputVec b) : ‖G.tiltMap θ s v z‖^2 ≤ A*(2/c)*‖E z‖^2 := by
      rw [G.tiltMap_apply,basis,mul_assoc A]
      exact (G.pair_angle hl low hq tc buf ok card pin fixed θ s
        (ne_of_mem_of_not_mem hv nz) true z).trans
        (mul_le_mul_of_nonneg_left (G.cost_gradient (G.toFrames θ) hc ht z) ha)
    have tr := trace_bound E (G.tiltMap θ s v) (mul_nonneg ha (by positivity)) dual
    simp only [G.tiltMap_apply,Nat.cast_ofNat] at tr
    exact tr.trans_eq (by unfold A; ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.weigh_cost hl hi hq tc card fixed pin θ R nz)
    (by positivity : 0 ≤ 8080*pointConstant/c))
  unfold routedTilt weigh
  rw [sum_comm,mul_sum V]
  refine sum_le_sum fun v hv => ?_
  rw [← mul_sum,sum_comm,mul_left_comm (8080*pointConstant/c)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun s _ => each v hv s

end Orient.Vib.Pinned.Net
