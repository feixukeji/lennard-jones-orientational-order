import Order.RoutedWork
import Order.PairTrace

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

set_option maxHeartbeats 850000 in
theorem routed_price (w : Window) (R : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} (G : Net b p y l a.analytic), l ≤ 1 → l ≤ p.L → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (V : Finset Lattice), 0 ∉ V →
      let μ := probability (P.energy t)
      let H := fun x => -(G.routedChange a θ R V x)/12
      Differentiable ℝ H ∧ ∃ loss, Budget μ loss (K*(G.rotationCost θ+b.fixed)) ∧
        ∀ z v, fderiv ℝ H z v ≤ -(G.routedScore θ R V z v)/12 +
          G.physicalCost (G.toFrames θ) c t v/8 + loss z := by
  obtain ⟨A,ha,work⟩ := routed_work w R
  obtain ⟨B,hb,size⟩ := Mod.lattice_fourth
  let D := 2*(4*A^2*B*(2/c))
  have dp : 0 < D := by unfold D; positivity
  have := pointConstant_pos
  refine ⟨D*((8+4040*pointConstant)/c)*(1000000000*B),by positivity,?_⟩
  filter_upwards [work,analytic_range w,tight_range w,chart_buffer w,domains w]
    with a est small tc buf dom
  intro l mem b p y C t G hi low ok card fixed pin F n m I bound hC P ht θ V nz μ H
  have hl : 0 < l := by linarith only [(dom.margin _ mem).gap,(dom.margin _ mem).eta]
  obtain ⟨sm,err⟩ := est l mem G ok card fixed θ V nz
  have fee := G.routed_moment hl hi low small.1 tc buf ok card pin fixed θ
    bound hc hC P ht R nz
  refine ⟨(sm.neg.div_const _).differentiable (by norm_num),_,(fee.mul dp.le).mono ?_,
    fun z v => G.routed_gradient hc ht ha θ (size V nz) sm z v ((err z).2 v)⟩
  have h := G.rotationCost_nn θ
  refine le_trans ?_ (le_of_eq (show D*((8+4040*pointConstant)/c *
    (1000000000*B*(G.rotationCost θ+b.fixed))) = _ by ring))
  have : fourthSum V ≤ B := size V nz
  gcongr

end Orient.Vib.Pinned.Net
