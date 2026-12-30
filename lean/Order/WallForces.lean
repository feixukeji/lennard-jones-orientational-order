import Order.WallBudget
import Order.WallScale
import Order.AngleMoment

/-! Uniform control of the force due to wall deletions and changes
of frame. Only the intrinsic Hessian is needed for the variance. -/
noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def motionCost := (55296+55296*(8*pointConstant))*120*260000

lemma motionCost_pos : 0 < motionCost := by
  have := pointConstant_pos
  unfold motionCost
  positivity

variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
    {c t : ℝ} (G : Net b p y (r.spacing j) r.a.analytic)

lemma weighted_motion (hl : 0 < r.spacing j) (hi : r.spacing j ≤ 1)
    (hq : r.a.analytic ≤ 1/100) (tc : TightCoverage r.a.analytic)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (ge : 1024 ≤ r.a.deepFactor) (θ : G.Angles)
    (decay : ∀ k : ℕ, exp (-((c/2+t/2/6)*r.a.b^2/18432)*r.a.β*2^k) * (2:ℝ)^k /
      r.a.b^2 ≤ (1/16:ℝ)^k) :
    (∑ i ∈ testsAt r j p b y, damping r.a c t i *
      (‖G.wallBase (G.toFrames θ) r.a i‖^2 + G.driftCost θ i)) ≤
      motionCost * G.rotationCost θ := by
  simpa only [one_mul,motionCost,damping] using G.wall_budget (t := t/2) (c := c/2)
    hl hi hq tc fixed pin ge θ one_pos decay

lemma price_motion {K : ℝ} (hK : 0 < K) (hc : 0 < c) (ht : 0 < t) (hβ : 0 < r.a.β)
    (θ : G.Angles) (i : TestIndex b (r.a.topBit j)) :
    wallPrice r.a c t K i * G.driftCost θ i ≤ K*(damping r.a c t i *
      (‖G.wallBase (G.toFrames θ) r.a i‖^2 + G.driftCost θ i)) := by
  rw [damping_sq,mul_assoc]
  have pos := damping_pos r.a c t i
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (by rw [pow_two]; exact mul_le_of_le_one_right pos.le (damping_le hc ht hβ i))
    (le_add_of_nonneg_left (sq_nonneg _))
    (G.driftCost_nn θ i) pos.le) hK.le

set_option maxHeartbeats 1100000 in
theorem wall_forces (w : Window) (hc : 0 < c) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ r : Run, r.a = a → ∀ j,
      let l := r.spacing j
      0 < l → l ≤ 1 → 0 < a.b → 0 < a.β →
      ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l a.analytic} {n : ℕ},
      let I := testsAt r j p b y
      l ≤ p.L → (b.placed p y).card = b.fixed+b.free → Buffered a p b y l →
      b.K.Nonempty → b.K = univ.image (fun i => p.wrap (b.pin i)) →
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ θ : G.Angles, ∀ J ⊆ I,
      let A := G.toFrames θ
      ∀ (d : ℕ) (E : InputVec b ≃ₗ[ℝ] Vec d), (∀ z, ‖E z‖^2 = G.physicalCost A c t z) →
      ∃ g : ForceFamily (P.energy t) (probability (P.energy t)),
        g.expense ≤ B*(G.rotationCost θ + J.card) ∧
        (∀ v, g.penalty v = G.physicalCost A c t v) ∧
        ∀ z v, g.eval z v = G.wallFunctional A a n I J z v := by
  obtain ⟨K,hK,force⟩ := wall_force_family
  have := motionCost_pos
  refine ⟨32/c*(K*motionCost+64*K),by positivity,?_⟩
  filter_upwards [analytic_range w,tight_range w,deep_range w,chart_buffer w,
    wall_price_table w (half_pos hc)] with a tol tc ge buf price
  intro r eq j l hl hi hb hβ b p y C t F G n I low card ok pin fixed bound hC P ht θ J sub
    A d E basis
  subst a
  have atlas := fun i (h : i ∈ I) => G.wall_chart hl tol.1 tc fixed pin ge h
  obtain ⟨g,pay,pen,ev⟩ := force bound hc hC hb hβ price.2.1 atlas P ht A J sub d E basis
    (G.driftCost θ) (fun i _ => G.driftCost_nn θ i)
    (fun i h z => G.motion_dual hl low tol.1 tc buf ok card pin fixed price.1 θ i
      (G.deep_distance hl pin ge (mem_filter.mp h).2) true z)
  refine ⟨g,pay.trans ?_,pen,ev⟩
  have total := G.weighted_motion (j := j) (t := t) (c := c) hl hi tol.1 tc fixed pin ge θ
    (price.2.2 _ (half_pos ht).le)
  have first := (sum_le_sum (s := I) fun i _ => G.price_motion (j := j) hK hc ht hβ θ i)
  rw [← mul_sum] at first
  have fee := first.trans (mul_le_mul_of_nonneg_left total hK.le)
  rw [mul_assoc (32/c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := G.rotationCost_nn θ
  linarith only [fee,show 0 ≤ K*motionCost*J.card by positivity,
    show 0 ≤ 64*K*G.rotationCost θ by positivity]

end Orient.Vib.Pinned.Net
