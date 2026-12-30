import Orient.Vib.Mod.Split

/-! Conditional partition functions give the density of the projected
law. The constant Jacobian enters only through the normalization `A`. -/
noncomputable section
open MeasureTheory Set Real Filter Orient.Vib.FinVol
open scoped ENNReal NNReal RealInnerProductSpace
namespace Orient.Vib.Mod

variable {d k n : ℕ} (e : (Vec k × Vec n) ≃L[ℝ] Vec d)
    {K : Vec d → ℝ} {P : Measure (Vec d)} {c : ℝ}

lemma image_density {ρ : Vec d → ℝ≥0∞} (m : Measurable ρ) :
    ∃ J : ℝ, 0 < J ∧ (volume.withDensity ρ).map (imageMap e) =
      volume.withDensity (fun x => ENNReal.ofReal J * ∫⁻ y, ρ (e (x,y))) := by
  let μ := (volume : Measure (Vec d)).map e.symm
  let ν : Measure (Vec k × Vec n) := volume.prod volume
  have : μ.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map volume
  let J := Measure.addHaarScalarFactor μ ν
  have hJ : 0 < J := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have eq : μ = (J : ℝ≥0∞) • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨J,by exact_mod_cast hJ,?_⟩
  ext s hs
  have g := (imageMap e).continuous.measurable
  have f : Measurable (fun z => ρ (e z)) := m.comp e.continuous.measurable
  have p := setLIntegral_map (μ := (volume : Measure (Vec d)))
    (hs.prod (MeasurableSet.univ (α := Vec n))) f e.symm.continuous.measurable
  have a : e.symm ⁻¹' (s ×ˢ univ) = imageMap e ⁻¹' s := by
    ext x
    simp only [mem_preimage,mem_prod,mem_univ,and_true]
    rfl
  rw [a] at p
  simp only [ContinuousLinearEquiv.apply_symm_apply] at p
  rw [Measure.map_apply g hs,withDensity_apply _ (g hs),← p,withDensity_apply _ hs,
    ← show μ = (volume : Measure (Vec d)).map e.symm from rfl,eq,
    setLIntegral_smul_measure,smul_eq_mul,ENNReal.ofReal_coe_nnreal,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  unfold ν
  rw [setLIntegral_prod _ f.aemeasurable,Measure.restrict_univ]

lemma fiber_density (hi : ∀ w, ‖e (0,w)‖ = ‖w‖) (hk : SmoothEnergy K)
    (hp : Boltzmann K P) :
    let F := fun x => canonical (fiber_smooth e hi hk x)
    ∃ A, P.map (imageMap e) = volume.withDensity
      (fun x => ENNReal.ofReal (prob (fun y => A - (F y).value) x)) := by
  intro F
  obtain ⟨Z,hZ,he⟩ := hp.2
  have m := hk.1.continuous
  obtain ⟨J,hJ,q⟩ := image_density e
    (ρ := fun z => ENNReal.ofReal (exp (-K z)/Z)) (by fun_prop)
  refine ⟨Real.log Z-Real.log J,?_⟩
  rw [he,q]
  congr 1
  funext x
  let f := fun y => K (e (x,y))
  have s : SmoothEnergy f := fiber_smooth e hi hk x
  have a : Integrable (fun y => exp (-K (e (x,y)))/Z) := (prob_integrable s).div_const Z
  rw [← ofReal_integral_eq_lintegral_ofReal a
    (.of_forall fun _ => div_nonneg (exp_pos _).le hZ.le),← ENNReal.ofReal_mul hJ.le,
    integral_div]
  change ENNReal.ofReal (J*((∫ y, prob f y)/Z)) =
    ENNReal.ofReal (exp (-(Real.log Z-Real.log J-Real.log (∫ y, prob f y))))
  rw [neg_sub,exp_sub,exp_sub,exp_log (prob_pos s),exp_log hZ,exp_log hJ]
  congr 1
  field_simp

lemma joint (hi : ∀ w, ‖e (0,w)‖ = ‖w‖) (hk : SmoothEnergy K) {ψ : Vec k → ℝ}
    (cv : ConvexOn ℝ univ (fun z => K z - ψ (imageMap e z))) :
    Joint (fun x => canonical (fiber_smooth e hi hk x)) ψ := by
  have q : ConvexOn ℝ univ (fun z => K (e z) - ψ (imageMap e (e z))) :=
    cv.comp_linearMap e.toLinearEquiv.toLinearMap
  simp_rw [image_apply] at q
  exact q

lemma chart_of_split (hi : ∀ w, ‖e (0,w)‖ = ‖w‖) (hd : k ≤ 4)
    (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (center : ∀ f : Vec d →L[ℝ] ℝ, (∫ z, f z ∂P) = 0)
    (cv : ConvexOn ℝ univ (fun z => K z - penalty c (imageMap e z))) :
    Nonempty (WallChart P (imageMap e) c) := by
  obtain ⟨A,hA⟩ := fiber_density e hi hk hp
  refine ⟨⟨hd,fun l => center (l.comp (imageMap e)),n,_,A,
    joint e hi hk ?_,joint e hi hk cv,hA⟩⟩
  simpa using convex_energy hk

end Orient.Vib.Mod
