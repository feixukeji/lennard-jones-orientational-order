import SunHu.Load

/-! §9.3 closed for stationary Gibbs measures. Campbell's formula
converts the one-square energy bound to the two tests for translations. -/
open LJ LJ.Local LJ.Low LJ.LowStatement MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section
namespace SunHu.Cutoff
variable {p : Powers} {β μ : ℝ} {P : Measure Config}

theorem campbell_test (s : Stationary P) {G : Config → Plane → ℝ≥0∞}
    (m : Measurable (Function.uncurry G)) (cov : ∀ X z x, G (X.shift z) (x+z) = G X x)
    (finite : (∫⁻ X, ∫⁻ x in Local.square 0 1, G X x ∂X.meas ∂P) ≠ ⊤)
    {f : Plane → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ X, ∫⁻ x, G X x * f x ∂X.meas ∂P) =
      (∫⁻ X, ∫⁻ x in Local.square 0 1, G X x ∂X.meas ∂P) * ∫⁻ x, f x := by
  have e : campbell P G = (∫⁻ X, ∫⁻ x in Local.square 0 1, G X x ∂X.meas ∂P) • volume := by
    ext B h
    rw [campbell_apply m h,Measure.smul_apply,smul_eq_mul,campbell_eq s m cov finite h]
  rw [←smul_eq_mul,←lintegral_smul_measure,←e,campbell,
    Measure.lintegral_bind (Kernel.measurable _).aemeasurable mf.aemeasurable]
  apply lintegral_congr
  intro X
  rw [Kernel.withDensity_apply _ m,Config.ker_apply,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (G X) from m.comp measurable_prodMk_left) mf]
  rfl

theorem transfer_sum {A : ℝ≥0∞} (finite : A ≠ ⊤)
    {f : Plane → ℝ} (nn : ∀ x, 0 ≤ f x) (i : Integrable f)
    {Y : Config → ℝ≥0∞} (m : Measurable Y)
    (bound : (∫⁻ X, Y X ∂P) = A * ∫⁻ x, ENNReal.ofReal (f x))
    {ι : Config → Type*} (g : ∀ X : Config, ι X → ℝ)
    (gn : ∀ X j, 0 ≤ g X j)
    (sum : ∀ X, Y X = ∑' j, ENNReal.ofReal (g X j)) :
    ∃ a : Config → ℝ, Integrable a P ∧ (∀ᵐ X ∂P, HasSum (g X) (a X)) ∧
      (∫ X, a X ∂P) ≤ A.toReal * ∫ x, f x := by
  have ne : (∫⁻ X, Y X ∂P) ≠ ⊤ := by
    rw [bound]
    exact ENNReal.mul_ne_top finite i.lintegral_lt_top.ne
  have ae := ae_lt_top m ne
  refine ⟨fun X => (Y X).toReal,integrable_toReal_of_lintegral_ne_top m.aemeasurable ne,?_,?_⟩
  · filter_upwards [ae] with X h
    rw [sum X] at h ⊢
    have a := ENNReal.summable_toReal h.ne
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (gn X _)] at a ⊢
    exact a.hasSum
  · rw [integral_toReal m.aemeasurable ae, bound,ENNReal.toReal_mul,
      ←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ nn),
      ENNReal.toReal_ofReal (integral_nonneg nn)]




theorem weighted_of_gibbs (g : GibbsState p.m p.n β μ P) (s : Stationary P)
    (hb : 0 < β) : Weighted P p := by
  have one := GB.density_ne_top p.n_gt p.hm g s hb
  have two := close_finite g s hb
  refine ⟨(density P).toReal,(∫⁻ X, ∫⁻ x in Local.square 0 1, pairMark (weight p) X x ∂X.meas ∂P).toReal,?_⟩
  intro r n
  let f := majorant r n
  have mf : Measurable (fun x => ENNReal.ofReal (f x)) := (majorant_meas _ _).ennreal_ofReal
  have m₁ := Config.measurable_lintegral (c:=id) measurable_id
    (f:=fun _ x => ENNReal.ofReal (f x)) (mf.comp measurable_snd)
  obtain ⟨a,ia,ea,ba⟩ := transfer_sum one (majorant_nn r n) (majorant_int r n)
    m₁ (intensity_lintegral s one mf) (ι:=fun X => X.1) (fun _ x => f x.val)
    (fun _ _ => majorant_nn _ _ _) (fun X => X.lintegral_meas _)
  have mw : Measurable (weight p) := by unfold weight; fun_prop
  have m₂ := Config.measurable_lintegral (c:=id) measurable_id
    (f:=fun X x => pairMark (weight p) X x * ENNReal.ofReal (f x))
    ((pairMark_meas mw).mul (mf.comp measurable_snd))
  have k := campbell_test s (pairMark_meas mw) (pairMark_shift _) two mf
  have pos (X) (z) : 0 ≤ rooted f (weight p) X z :=
    mul_nonneg (majorant_nn _ _ _) (by unfold weight; positivity)
  have eq (X : Config) :
      (∫⁻ x, pairMark (weight p) X x * ENNReal.ofReal (f x) ∂X.meas) =
        ∑' z, ENNReal.ofReal (rooted f (weight p) X z) := by
    rw [X.lintegral_meas,ENNReal.tsum_prod (f:=fun (x y : X.1) =>
      ENNReal.ofReal (rooted f (weight p) X (x,y)))]
    apply tsum_congr
    intro x
    rw [pairMark,X.lintegral_meas,←ENNReal.tsum_mul_right]
    apply tsum_congr
    intro y
    rw [rooted,ENNReal.ofReal_mul (majorant_nn _ _ _),mul_comm]
  obtain ⟨b,ib,eb,bb⟩ := transfer_sum two (majorant_nn r n) (majorant_int r n)
    m₂ k _ pos eq
  exact ⟨a,b,ia,ib,ea.and eb,ba,bb⟩

theorem work_of_gibbs (g : GibbsState p.m p.n β μ P) (s : Stationary P)
    (hb : 0 < β) : Work P := by
  have h := weighted_of_gibbs g s hb
  exact (estimate hb h (change_formula g (root_decay g s hb) h)).work

/-- Every tail restriction of a stationary tempered DLR law is
invariant under every translation. No intensity hypothesis is needed. -/
theorem stationary_tail (g : GibbsState p.m p.n β μ P) (s : Stationary P)
    (hb : 0 < β) : TailStationary P := by
  let := g.prob
  exact (work_of_gibbs g s hb).stationary

end SunHu.Cutoff

