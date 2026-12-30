import Order.Transport
import Orient.Swap.Str.Condition

/-! A linear change of all coordinates, with its Jacobian retained in
the potential. The normalization remains that of the original integral. -/
noncomputable section
open MeasureTheory Set Real
open scoped Classical ENNReal NNReal
namespace Orient.Swap.Str
open Couple

lemma volume_factor {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure F)] (T : E ≃L[ℝ] F) :
    ∃ J : ℝ, 0 < J ∧ (volume : Measure E).map T = ENNReal.ofReal J • volume := by
  let μ := (volume : Measure E).map T
  have : μ.IsAddHaarMeasure := T.isAddHaarMeasure_map volume
  let J := Measure.addHaarScalarFactor μ volume
  have hJ : 0 < J := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  refine ⟨J,by exact_mod_cast hJ,?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact Measure.isAddLeftInvariant_eq_smul μ volume

variable {d M : ℕ} {T : Field M ≃L[ℝ] Vec d} {J : ℝ}

lemma field_density (hJ : 0 < J)
    (vol : (volume : Measure (Field M)).map T = ENNReal.ofReal J • volume)
    {w : Field M → ℝ} (mw : Measurable w) (nw : ∀ x, 0 ≤ w x) :
    Density ((Couple.weighted volume w).map T) (fun y => J*w (T.symm y)) := by
  have m := mw.comp T.symm.continuous.measurable
  refine ⟨measurable_const.mul m,fun _ => mul_nonneg hJ.le (nw _),?_⟩
  ext S hs
  have e := setLIntegral_map (μ := (volume : Measure (Field M))) hs m.ennreal_ofReal
    T.continuous.measurable
  simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,vol,
    setLIntegral_smul_measure,smul_eq_mul] at e
  rw [Measure.map_apply T.continuous.measurable hs,Couple.weighted,
    withDensity_apply _ (T.continuous.measurable hs),withDensity_apply _ hs]
  simp only [ENNReal.ofReal_mul hJ.le,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact e.symm

theorem field_gibbs {K : Field M → ℝ} {S : Set (Field M)} {w : Field M → ℝ}
    {Z c : ℝ} (hc : 0 < c) (hJ : 0 < J)
    (vol : (volume : Measure (Field M)).map T = ENNReal.ofReal J • volume)
    (m : Measurable w) (nn : ∀ u, 0 ≤ w u) (unit : (∫⁻ u, ENNReal.ofReal (w u)) = 1)
    (sm : MeasurableSet S) (km : Measurable K) (low : ∃ b, ∀ u ∈ S, b ≤ K u)
    (on : ∀ u, 0 < w u → u ∈ S) (eq : ∀ u ∈ S, w u = exp (-K u-Z))
    (strong : ∀ x ∈ T.symm ⁻¹' S, ∀ y ∈ T.symm ⁻¹' S,
      let z := interpolate (1/2) (x,y)
      T.symm z ∈ S ∧ K (T.symm z) ≤ (K (T.symm x)+K (T.symm y))/2-c/8*‖x-y‖^2) :
    ∃ G : Gibbs d, G.Z = Z ∧ G.support = T.symm ⁻¹' S ∧
      G.K = (fun x => K (T.symm x)-log J) ∧
      G.P.map T.symm = Couple.weighted volume w := by
  let P := (Couple.weighted volume w).map T
  let q := fun y => J*w (T.symm y)
  let V := fun y => K (T.symm y)-log J
  let B := T.symm ⁻¹' S
  have pr : IsProbabilityMeasure (Couple.weighted volume w) := by
    constructor
    rwa [Couple.weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr pr
  have den : Density P q := field_density hJ vol m nn
  have pos (x) (hx : 0 < q x) : x ∈ B := on _ (pos_of_mul_pos_right hx hJ.le)
  have law (x) (hx : x ∈ B) : q x = exp (-V x-Z) := by
    rw [show q x = J*w (T.symm x) from rfl,eq _ hx,show -V x-Z = log J+(-K (T.symm x)-Z)
      by unfold V; ring,exp_add,exp_log hJ]
  have bounded : ∃ b, ∀ y ∈ B, b ≤ V y := by
    obtain ⟨b,lb⟩ := low
    exact ⟨b-log J,fun y hy => sub_le_sub (lb (T.symm y) hy) le_rfl⟩
  have mid : ∀ x ∈ B, ∀ y ∈ B, let z := interpolate (1/2) (x,y)
      z ∈ B ∧ V z ≤ (V x+V y)/2-c/8*‖x-y‖^2 := by
    intro x hx y hy z
    obtain ⟨ok,le⟩ := strong x hx y hy
    exact ⟨ok,(sub_le_sub le (le_refl (log J))).trans_eq (by unfold V; ring)⟩
  have mv : Measurable V := (km.comp T.symm.continuous.measurable).sub_const _
  obtain ⟨int,lp,norm⟩ := boltzmann_moments hc mv bounded mid den pos law
  refine ⟨⟨V,Z,B,T.symm.continuous.measurable sm,mv,bounded,P,prob,lp,int,q,den,norm,
    den.pos.mono pos,law⟩,rfl,rfl,rfl,?_⟩
  change P.map T.symm = _
  unfold P
  rw [Measure.map_map T.symm.continuous.measurable T.continuous.measurable,
    show (T.symm ∘ T) = id from funext T.symm_apply_apply,Measure.map_id]

end Orient.Swap.Str
