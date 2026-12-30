import Order.CombinedMotion

/-! The pressure difference on the actual pair of graphs. This is
the reduction to the linear terms in Appendix C, with the force costs
already estimated. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def firstOrder {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    (r : Run) (j : ℕ) (θ : G.Angles) (R : ℝ) (n k : ℕ) (μ : Measure (InputVec b)) :=
  G.smoothLinear r.a (r.U j) θ R n μ +
    ∫ z, G.wallLinear (G.toFrames θ) r.a k (testsAt r j p b y) z ∂μ

set_option maxHeartbeats 1300000 in
theorem linear_pressure (w : Window) (R : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ r : Run, r.a = a → ∀ j, r.Input j → a.Valid → 0 < a.β →
      let l := r.spacing j
      l ∈ interval a.w → l ≤ 1 → ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ}
      (G : Net b p y l a.analytic), l ≤ p.L → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → separated p a.η (b.placed p y) →
      b.K = univ.image (fun i => p.wrap (b.pin i)) → b.K.Nonempty →
      ∀ T ≥ (1:ℝ), ∀ (n : ℕ) (v : Copies b), p.L ≤ 16*2^n → R ≤ 2^n/(2*l) →
      let E := fun phys => G.smoothEnergy phys a (r.U j) R T v n
      let I := testsAt r j p b y
      (∀ phys, G.bounds phys c C (E phys)) → 0 < C → ∀ k : ℕ,
      ∀ P : MassPath (G.lattice (E false) a k I), 0 < t →
      ∀ (θ : G.Angles), ∀ J ⊆ I, ∀ Q : MassPath
        (G.physicalEnergy (E true) (G.toFrames θ) a k (I \ J)),
      let μ := probability (P.energy t)
      Q.logZ t - P.logZ t + G.firstOrder r j θ R n k μ ≤
        K*(G.rotationCost θ + b.fixed + J.card) := by
  obtain ⟨B,hb,sm⟩ := smooth_motion w R hc
  obtain ⟨A,ha,tan⟩ := motion_pressure w hc
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [sm,tan,domains w] with a smooth tangent dom
  intro r eq j inp val hβ l mem hi b p y C t G low ok card sep fixed pin T hT n v width big E I
    bound hC k P ht θ J sub Q μ
  subst a
  obtain ⟨reg,norm,_⟩ := graph_input val inp
  have hl : 0 < l := by linarith only [(dom.margin _ mem).eta,(dom.margin _ mem).gap]
  obtain ⟨_,_,g,loss,pen,int,force,pay⟩ :=
    smooth l mem G reg norm hi low ok card sep fixed pin T hT n v width big (bound false) hC P ht θ
  have bpos : 0 < r.a.b := val.2.2.2.2.2.2.2.1
  have cost := (tangent r rfl j hl hi bpos hβ low card ok pin fixed
    (bound false) (bound true) hC P ht θ J sub).2.2 Q g pen loss int force
  unfold firstOrder
  linarith only [cost,pay,mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) b.fixed),
    mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) J.card)]

end Orient.Vib.Pinned.Net
