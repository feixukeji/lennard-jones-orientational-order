import Order.PairTrace
import Order.PairVariance

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem routed_family (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} (G : Net b p y l a.analytic), l ≤ 1 → l ≤ p.L → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (R : ℝ) (V : Finset Lattice), 0 ∉ V →
      ∃ g : ForceFamily (P.energy t) (probability (P.energy t)),
        g.expense ≤ K*(G.rotationCost θ+b.fixed) ∧
        (∀ v, g.penalty v = G.physicalCost (G.toFrames θ) c t v) ∧
        ∀ z v, g.eval z v = -(G.routedScore θ R V z v)/12 := by
  obtain ⟨B,hB,variance⟩ := pair_variance w hc
  obtain ⟨D,hD,fourth⟩ := Mod.lattice_fourth
  have := pointConstant_pos
  refine ⟨B*D*(8080*pointConstant/c*(1000000000*D)),by positivity,?_⟩
  filter_upwards [variance,domains w,analytic_range w,tight_range w,chart_buffer w]
    with a est dom small tc buf
  intro l mem b p y C t G hi low ok card fixed pin F n m I bound hC P ht θ R V nz
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  obtain ⟨d,E,basis⟩ := G.physical_basis (G.toFrames θ) hc ht
  let drive (z : InputVec b) := -(12:ℝ)⁻¹ • G.routedScore θ R V z
  have eval (z v : InputVec b) : drive z v = -(G.routedScore θ R V z v)/12 := by
    simp only [drive,smul_apply,smul_eq_mul,div_eq_inv_mul,neg_mul,mul_neg]
  let bill (i : Fin d) := B*fourthSum V * G.routedTilt θ R V (testDir E i)
  have test (i : Fin d) : ∃ T : ForceTest (P.energy t) (probability (P.energy t))
      (fun z => drive z (testDir E i)), T.expense ≤ bill i := by
    rw [funext fun z => eval z (testDir E i)]
    exact est l mem bound hC P ht θ R V nz (testDir E i)
  obtain ⟨g,pay,pen,ev⟩ := linear_family E drive bill test
  refine ⟨g,pay.trans ?_,fun v => (pen v).trans (basis v),fun z v => (ev z v).trans (eval z v)⟩
  have tr := G.routed_trace hl hi low small.1 tc buf ok card pin fixed θ hc ht E basis R nz
  have cap : fourthSum V ≤ D := fourth V nz
  have nn := fourthSum_nn V
  have rot := G.rotationCost_nn θ
  unfold bill
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left tr (mul_nonneg hB.le nn)).trans ?_
  calc
    _ ≤ B*D*(8080*pointConstant/c*(1000000000*D*(G.rotationCost θ+b.fixed))) := by gcongr
    _ = _ := by ring

end Orient.Vib.Pinned.Net
