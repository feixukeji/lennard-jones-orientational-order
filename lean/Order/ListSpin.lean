import Order.RotationTest

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem list_spin_moment (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {L C t : ℝ} {U : Correction} (G : Net b p y l a.analytic), l ≤ p.L →
      Regular a.η L U → PlaneNorm a.η U a.normBudget → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (k : ℕ) (s : G.Sites), s ∈ G.core (listRadius a) k →
      let T := listRadius a*2^k
      let μ := probability (P.energy t)
      let f := fun z => G.listScore a U θ k s z z
      Integrable f μ ∧ |∫ z, f z ∂μ| ≤
        K*(4/63:ℝ)^k * listLog T * (1+8*T) * (G.patchBill θ s (listWidth T)+(T^2)⁻¹) := by
  have hk : 1 ≤ momentFactor c := by
    have := MaxLinear.planeCost_pos 1
    have := pointConstant_pos
    unfold momentFactor
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨momentFactor c, zero_lt_one.trans_le hk, ?_⟩
  filter_upwards [score_table w, half_margin w, Block.trace_table w 0 0,
    analytic_range w, tight_range w, chart_buffer w] with a score margins par small tc buf
  intro l mem b p y L C t U G low reg norm ok card fixed pin F n m I bound hC P ht θ k s hs T μ f
  have mar := margins.2.2 l mem
  have hl : 0 < l := by linarith only [mar.eta, mar.gap]
  have hb : 5 ≤ listRadius a := by rw [par.2.2.1]; exact radius_five w
  have tp : 0 < T := mul_pos (zero_lt_one.trans_le par.2.2.2) (by positivity)
  have fee := G.motion_moment hl low small.1 tc buf ok card pin fixed θ bound hc hC P ht
    tp.le (G.core_depth hl pin hb hs)
  have cont : Continuous f := by
    have sm := (G.probe_smooth mar reg θ k s).fderiv_right (m := 1) (by norm_num)
    have zero : ContDiff ℝ 1 (fun _ : InputVec b => (0 : InputVec b)) := contDiff_const
    exact ((sm.comp (contDiff_id.prodMk zero)).clm_apply (zero.prodMk contDiff_id)).continuous
  have : IsProbabilityMeasure μ := (probability_gibbs (P.regular ht)).1
  have hw : 0 ≤ (4/63:ℝ)^k := by positivity
  obtain ⟨int, price⟩ := rotation_bound (μ := μ) (f := f) tp hw (G.motionSize θ T s)
    fee cont.aestronglyMeasurable (fun z => (score G mar reg norm θ k s z z 0).1)
    (G.motionSize_nn θ T s)
  let A := momentFactor c * listLog T
  let B := G.patchBill θ s (listWidth T)
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hk (listLog_ge tp.le)
  have bn : 0 ≤ B := G.patchBill_nn ..
  have extra : 1/T ≤ T*(A*(T^2)⁻¹) := by
    refine (div_le_div_of_nonneg_right ha tp.le).trans_eq ?_
    field_simp
  refine ⟨int, price.trans ?_⟩
  calc
    _ ≤ (4/63:ℝ)^k * (T*(A*B) + T*(A*(T^2)⁻¹)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl extra) hw
    _ = (4/63:ℝ)^k * A * T * (B+(T^2)⁻¹) := by ring
    _ ≤ (4/63:ℝ)^k * A * (1+8*T) * (B+(T^2)⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [tp])
        (mul_nonneg hw (zero_le_one.trans ha))) (add_nonneg bn (by positivity))
    _ = _ := by unfold A B; ring

end Orient.Vib.Pinned.Net
