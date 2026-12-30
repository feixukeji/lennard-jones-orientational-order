import Order.GuardVariance

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem guard_family (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ {b : Record} {p : Period} {y : b.Space}
      {l L C t : ℝ} {U : Correction} (G : Net b p y l a.analytic),
      Margin a (l/2) → Regular a.η L U → PlaneNorm a.η U a.normBudget →
      l ≤ 1 → l ≤ p.L → Buffered a p b y l → (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (N : ℕ) (f : InputVec b →L[ℝ] ℝ),
      ∃ g : ForceFamily (P.energy t) (probability (P.energy t)),
        g.expense ≤ K*G.rotationCost θ ∧
        (∀ v, g.penalty v = G.physicalCost (G.toFrames θ) c t v) ∧
        ∀ z v, g.eval z v = f v - G.totalScore a U θ N z v / 6 := by
  have hb : 5 ≤ Mod.radius w := by
    have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans h)
    unfold Mod.radius
    linarith only [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  obtain ⟨A,hA,series⟩ := motion_series hb 1
  have tp : 0 < traceAllowance c := by
    have := pointConstant_pos
    unfold traceAllowance
    positivity
  refine ⟨384*A/c*(32*traceAllowance c*A),by positivity,?_⟩
  filter_upwards [guard_variance w,Block.trace_table w 0 0,analytic_range w,tight_range w,
    chart_buffer w] with a variance par small tc buf
  intro b p y l L C t U G mar reg norm hi low ok card fixed pin F n m I bound hC P ht θ N f
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have rad : 5 ≤ listRadius a := by rw [par.2.2.1]; exact hb
  have cap : seriesSum (listRadius a) 1 N ≤ A := by rw [par.2.2.1]; exact series N
  obtain ⟨d,E,basis⟩ := G.physical_basis (G.toFrames θ) hc ht
  let drive (z : InputVec b) := f - (6:ℝ)⁻¹ • G.totalScore a U θ N z
  have eval (z v : InputVec b) : drive z v = f v - G.totalScore a U θ N z v / 6 := by
    unfold drive
    rw [sub_apply,smul_apply,smul_eq_mul,div_eq_inv_mul]
  let bill (σ : Signs d) := 384*A/c * G.motionTotal θ (listRadius a) N (signDir E σ)
  have test (σ : Signs d) : ∃ T : ForceTest (P.energy t) (probability (P.energy t))
      (fun z => drive z (signDir E σ)), T.expense ≤ bill σ := by
    rw [funext fun z => eval z (signDir E σ)]
    obtain ⟨T,pay⟩ := variance G mar reg norm rad fixed pin bound hc hC P ht θ N
      (signDir E σ) (f (signDir E σ))
    exact ⟨T,pay.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by norm_num)) hc.le)
      (G.motionTotal_nn ..))⟩
  obtain ⟨g,pay,pen,ev⟩ := signed_family E drive bill test
  refine ⟨g,pay.trans ?_,fun v => (pen v).trans (basis v),fun z v => (ev z v).trans (eval z v)⟩
  have tr := G.total_trace hl hi low small.1 tc buf ok card pin fixed θ hc ht E basis rad N
  have nn := G.rotationCost_nn θ
  have total := tr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap
    (by positivity : 0 ≤ 32*traceAllowance c * G.rotationCost θ)) (Nat.cast_nonneg _))
  unfold bill
  rw [← mul_sum,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 384*A/c)).trans_eq (by ring)

end Orient.Vib.Pinned.Net
