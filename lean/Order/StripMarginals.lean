import Order.EntropySpace

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Orient.Swap

theorem attach_marginals {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    {J : Measure (X × X)} {ρ : Measure A} {σ : Measure B}
    [IsProbabilityMeasure J] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {f : X × A → ℝ≥0∞} {g : X × B → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (nf : ∀ᵐ x ∂J.map Prod.fst, ∫⁻ a, f (x,a) ∂ρ = 1)
    (ng : ∀ᵐ x ∂J.map Prod.snd, ∫⁻ b, g (x,b) ∂σ = 1) :
    let L := attachPair J ρ σ f g
    L.map Prod.fst = J ∧
    L.map (stripOutput Prod.fst Prod.fst) = attachLaw (J.map Prod.fst) ρ f ∧
    L.map (stripOutput Prod.snd Prod.snd) = attachLaw (J.map Prod.snd) σ g := by
  intro L
  have nfJ := ae_of_ae_map measurable_fst.aemeasurable nf
  have ngJ := ae_of_ae_map measurable_snd.aemeasurable ng
  have integrate (u : (X × X) × A × B → ℝ≥0∞) (hu : Measurable u) :
      ∫⁻ z, u z ∂L = ∫⁻ x, ∫⁻ y, f (x.1, y.1) * g (x.2, y.2) * u (x, y) ∂ρ.prod σ ∂J := by
    have hd : Measurable (fun z : (X × X) × A × B => f (z.1.1, z.2.1) * g (z.1.2, z.2.2)) := by
      fun_prop
    unfold L attachPair
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hu]
    exact lintegral_prod _ (hd.mul hu).aemeasurable
  -- For fixed strip coordinates, the two auxiliary integrals factor.
  have factor (x : X × X) {u : X × A → ℝ≥0∞} {v : X × B → ℝ≥0∞}
      (hu : Measurable u) (hv : Measurable v) :
      ∫⁻ y, u (x.1, y.1) * v (x.2, y.2) ∂ρ.prod σ =
        (∫⁻ a, u (x.1, a) ∂ρ) * ∫⁻ b, v (x.2, b) ∂σ :=
    lintegral_prod_mul (f := fun a => u (x.1, a)) (g := fun b => v (x.2, b))
      (by fun_prop) (by fun_prop)
  refine ⟨?_, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [lintegral_map hφ measurable_fst, integrate (fun z => φ z.1) (hφ.comp measurable_fst)]
    apply lintegral_congr_ae
    filter_upwards [nfJ, ngJ] with x hfx hgx
    rw [lintegral_mul_const, factor x hf hg, hfx, hgx, one_mul, one_mul]
    fun_prop
  · refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have hp : Measurable (stripOutput (X := X) (A := A) (B := B) Prod.fst Prod.fst) := by
      unfold stripOutput
      fun_prop
    unfold attachLaw
    rw [lintegral_map hφ hp, integrate (fun z => φ (stripOutput Prod.fst Prod.fst z)) (hφ.comp hp),
      lintegral_withDensity_eq_lintegral_mul _ hf hφ, lintegral_prod _ (hf.mul hφ).aemeasurable,
      lintegral_map (hf.mul hφ).lintegral_prod_right' measurable_fst]
    apply lintegral_congr_ae
    filter_upwards [ngJ] with x hgx
    simpa only [stripOutput, Pi.mul_apply, mul_right_comm _ (g _) (φ _), hgx, mul_one] using
      factor x (hf.mul hφ) hg
  · refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have hp : Measurable (stripOutput (X := X) (A := A) (B := B) Prod.snd Prod.snd) := by
      unfold stripOutput
      fun_prop
    unfold attachLaw
    rw [lintegral_map hφ hp, integrate (fun z => φ (stripOutput Prod.snd Prod.snd z)) (hφ.comp hp),
      lintegral_withDensity_eq_lintegral_mul _ hg hφ, lintegral_prod _ (hg.mul hφ).aemeasurable,
      lintegral_map (hg.mul hφ).lintegral_prod_right' measurable_snd]
    apply lintegral_congr_ae
    filter_upwards [nfJ] with x hfx
    simpa only [stripOutput, Pi.mul_apply, mul_assoc, hfx, one_mul] using
      factor x hf (hg.mul hφ)

end Orient.Swap
