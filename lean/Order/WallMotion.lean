import Order.WallLinear

/-! Uniform deletion cost and restoration of the linear response in
the actual graph measure. -/
noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

set_option maxHeartbeats 1000000 in
theorem wall_motion (w : Window) {c : ℝ} (hc : 0 < c) :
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
      let μ := probability (P.energy t)
      Integrable (G.wallResponse A a n I J) μ ∧ Integrable (G.wallLinear A a n I) μ ∧
      (∫ z, G.wallResponse A a n I J z ∂μ) + (∫ z, G.wallLinear A a n I z ∂μ) ≤
        B*(G.rotationCost θ + J.card) := by
  obtain ⟨K,hK,est⟩ := strong_wall (by decide : 2 ≠ 0)
  have := motionCost_pos
  refine ⟨K+256/c+(1+4/c)*motionCost,by positivity,?_⟩
  filter_upwards [analytic_range w,tight_range w,deep_range w,chart_buffer w,
    wall_price_table w (half_pos hc)] with a tol tc ge buf price
  intro r eq j l hl hi hb hβ b p y C t F G n I low card ok pin fixed bound hC P ht θ J sub A μ
  subst a
  have atlas := fun i (h : i ∈ I) => G.wall_chart hl tol.1 tc fixed pin ge h
  have str (i) (h : i ∈ I) := est bound hc hC hb hβ P ht i h (atlas i h)
  obtain ⟨ir,il,fee⟩ := restore_walls bound hc hC P ht hb hβ price.2.1 atlas str A sub
    (G.driftCost θ) (fun i _ => G.driftCost_nn θ i)
    (fun i h z => G.motion_dual hl low tol.1 tc buf ok card pin fixed price.1 θ i
      (G.deep_distance hl pin ge (mem_filter.mp h).2) false z)
  have total := G.weighted_motion (j := j) (t := t) (c := c) hl hi tol.1 tc fixed pin ge θ
    (price.2.2 _ (half_pos ht).le)
  refine ⟨ir,il,fee.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left total
    (by positivity : 0 ≤ 1+4/c))).trans ?_)⟩
  have := G.rotationCost_nn θ
  linarith only [show 0 ≤ (K+256/c)*G.rotationCost θ by positivity,
    show 0 ≤ (1+4/c)*motionCost*J.card by positivity]

end Orient.Vib.Pinned.Net
