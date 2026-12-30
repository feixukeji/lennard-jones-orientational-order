import Order.GuardSums

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l c C t B : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma total_moment (hl : 0 < l) (hi : l ≤ 1) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hb : 5 ≤ B) (N : ℕ) :
    Budget (probability (P.energy t)) (G.motionTotal θ B N)
      (32*momentFactor c * G.rotationCost θ *
        ∑ k ∈ range N, (4/63:ℝ)^k * (listLog (B*2^k))^2 * (1+8*(B*2^k))^3) := by
  have bp : 0 < B := by linarith only [hb]
  have mp : 0 ≤ momentFactor c := by
    have := pointConstant_pos
    have := MaxLinear.planeCost_pos 1
    unfold momentFactor
    positivity
  unfold motionTotal
  rw [mul_sum]
  refine Budget.sum fun k _ => ?_
  have hT : 0 ≤ B*2^k := by positivity
  have lp := zero_le_one.trans (listLog_ge hT)
  have total := Budget.sum (s := G.core B k) fun s hs =>
    G.motion_moment hl low hq tc buf ok card pin fixed θ bound hc hC P ht hT
      (G.core_depth hl pin hb hs)
  refine (total.mul (by positivity : 0 ≤ (4/63:ℝ)^k)).mono ?_
  rw [← mul_sum]
  have size : 1 ≤ 1+8*(B*2^k) := le_add_of_nonneg_right (by positivity)
  have offset := (G.dynamic_offset hl hi hq tc fixed pin hb θ k).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ size (by decide : 2 ≤ 3)) (by positivity)) (G.rotationCost_nn θ))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left offset
    (mul_nonneg mp lp)) (by positivity : 0 ≤ (4/63:ℝ)^k)).trans_eq ?_
  ring

lemma total_trace (hl : 0 < l) (hi : l ≤ 1) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles)
    (hc : 0 < c) (ht : 0 < t) {d : ℕ}
    (E : InputVec b ≃ₗ[ℝ] Vec d) (basis : ∀ z, ‖E z‖^2 = G.physicalCost (G.toFrames θ) c t z)
    (hb : 5 ≤ B) (N : ℕ) :
    (∑ σ, G.motionTotal θ B N (signDir E σ)) ≤
      (Fintype.card (Signs d):ℝ)*(32*traceAllowance c * G.rotationCost θ *
        ∑ k ∈ range N, (4/63:ℝ)^k * (listLog (B*2^k))^1 * (1+8*(B*2^k))^3) := by
  have bp : 0 < B := by linarith only [hb]
  have tp : 0 ≤ traceAllowance c := by
    have := pointConstant_pos
    unfold traceAllowance
    positivity
  unfold motionTotal
  rw [sum_comm,mul_sum (range N),mul_sum (range N)]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum,sum_comm]
  have hT : 0 ≤ B*2^k := by positivity
  have total := sum_le_sum (s := G.core B k) fun s hs =>
    G.motion_trace hl low hq tc buf ok card pin fixed θ hc ht E basis hT
      (G.core_depth hl pin hb hs)
  rw [← mul_sum,← mul_sum] at total
  have offset := mul_le_mul_of_nonneg_left (G.dynamic_offset hl hi hq tc fixed pin hb θ k)
    (by positivity : 0 ≤ traceAllowance c*(1+8*(B*2^k)))
  refine (mul_le_mul_of_nonneg_left (total.trans (mul_le_mul_of_nonneg_left offset
    (Nat.cast_nonneg _))) (by positivity : 0 ≤ (4/63:ℝ)^k)).trans_eq ?_
  ring

end Orient.Vib.Pinned.Net
