import Order.RoutedWork
import Order.PairTrace
import Order.PairIntegral

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem routed_expectation (w : Window) (R : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} (G : Net b p y l a.analytic), l ≤ 1 → l ≤ p.L → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (V : Finset Lattice), 0 ∉ V →
      let μ := probability (P.energy t)
      let H := fun x => -(G.routedChange a θ R V x)/12
      Integrable H μ ∧ Integrable (G.routedDrift a θ R V) μ ∧
        |(∫ z, H z ∂μ) + (∫ z, G.routedDrift a θ R V z ∂μ)/12| ≤
          K*(G.rotationCost θ+b.fixed) := by
  obtain ⟨A,hA,work⟩ := routed_work w R
  obtain ⟨D,hD,fourth⟩ := Mod.lattice_fourth
  have := pointConstant_pos
  let K := A*((8+4040*pointConstant)/c * (1000000000*D))
  refine ⟨K/12,by unfold K; positivity,?_⟩
  filter_upwards [work,pair_drift_integrable w,analytic_range w,tight_range w,
    chart_buffer w,domains w] with a est integrable small tc buf dom
  intro l mem b p y C t G hi low ok card fixed pin F n m I bound hC P ht θ V nz μ H
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  obtain ⟨sm,err⟩ := est l mem G ok card fixed θ V nz
  have drift := integrable l mem G θ R V nz μ
    (gibbs_second (P.regular ht) (probability_gibbs (P.regular ht)))
  have moment := G.routed_moment hl hi low small.1 tc buf ok card pin fixed θ
    bound hc hC P ht R nz
  have pay : Budget μ (fun z => A*G.routedCost θ R V z) (K*(G.rotationCost θ+b.fixed)) := by
    refine (moment.mul hA.le).mono ?_
    have nn := G.rotationCost_nn θ
    have le : fourthSum V ≤ D := fourth V nz
    unfold K
    rw [mul_assoc A,mul_assoc ((8+4040*pointConstant)/c)]
    gcongr
  have change : Integrable (G.routedChange a θ R V) μ := by
    refine (pay.1.add drift.abs).mono' sm.continuous.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (err z).1)
  refine ⟨change.neg.div_const _,drift,?_⟩
  have cost := (norm_integral_le_integral_norm (μ := μ)
    (fun z => G.routedChange a θ R V z - G.routedDrift a θ R V z)).trans
    ((integral_mono (change.sub drift).norm pay.1 (fun z => (err z).1)).trans pay.2)
  rw [integral_sub change drift,Real.norm_eq_abs] at cost
  unfold H
  rw [integral_div,integral_neg,← add_div,neg_add_eq_sub,abs_div,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ) < 12),div_mul_eq_mul_div K]
  exact div_le_div_of_nonneg_right cost (by norm_num)

end Orient.Vib.Pinned.Net
