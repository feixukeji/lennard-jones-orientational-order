import Orient.Swap.Jet.Normalize

/-! Real integrals on a fixed space of labelled particles. The choice of
coordinates keeps repetitions, including on the diagonals, as in `integrate`. -/
noncomputable section
open LJ Set MeasureTheory Filter Topology Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.Jet

abbrev Colours (k : ℕ) := Σ n : ℕ, Fin n → Fin k → Bool
abbrev Sample (k : ℕ) := Σ i : Colours k, Fin i.1 → Plane

variable {k : ℕ} {B : Set Plane}

def cloud (x : Sample k) : Cloud :=
  Finset.univ.image fun i =>
    (x.2 i,(Finset.univ.filter fun b => x.1.2 i b).image Fin.val)

lemma measurable_slice (i : Colours k) :
    Measurable (fun x => (⟨i,x⟩ : Sample k)) :=
  fun _ h => MeasurableSpace.measurableSet_iInf.mp h i

lemma measurable_samples {E : Type} [MeasurableSpace E] {g : Sample k → E}
    (h : ∀ i : Colours k, Measurable fun x => g ⟨i,x⟩) : Measurable g :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun i => h i hs

def reference (k : ℕ) (B : Set Plane) : Measure (Sample k) :=
  Measure.sum fun i : Colours k => (i.1.factorial : ℝ≥0∞)⁻¹ •
    (volume.restrict (univ.pi fun _ : Fin i.1 => B)).map
      (fun x => (⟨i,x⟩ : Sample k))

theorem reference_eq {f : Cloud → ℝ≥0∞} (hf : Measurable fun x : Sample k => f (cloud x)) :
    (∫⁻ x, f (cloud x) ∂reference k B) = integrate k B f := by
  rw [reference,lintegral_sum_measure,ENNReal.tsum_sigma',integrate]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype,lintegral_finsetSum _ (by
    intro σ _
    exact hf.comp (measurable_slice ⟨n,σ⟩)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [lintegral_smul_measure,lintegral_map hf (measurable_slice _)]
  rfl

lemma reference_finite (k : ℕ) (hb : volume B ≠ ⊤) : IsFiniteMeasure (reference k B) := by
  have e := reference_eq (k := k) (B := B) (f := fun _ => 1) measurable_const
  rw [mass_one k hb,lintegral_one] at e
  exact ⟨e.trans_lt ENNReal.ofReal_lt_top⟩

theorem reference_real {f : Cloud → ℝ} (nn : ∀ A, 0 ≤ f A)
    (hf : Measurable fun x : Sample k => f (cloud x)) :
    (∫ x, f (cloud x) ∂reference k B) = (integrate k B fun A => ENNReal.ofReal (f A)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => nn _) hf.aestronglyMeasurable,
    reference_eq (f := fun A => ENNReal.ofReal (f A)) hf.ennreal_ofReal]

theorem reference_abs {f : Cloud → ℝ} (hf : Measurable fun x : Sample k => f (cloud x)) :
    ENNReal.ofReal |∫ x, f (cloud x) ∂reference k B| ≤
      integrate k B fun A => ENNReal.ofReal |f A| := by
  rw [← reference_eq (f := fun A => ENNReal.ofReal |f A|)
    (continuous_abs.measurable.comp hf).ennreal_ofReal]
  simpa only [Real.enorm_eq_ofReal_abs] using
    (enorm_integral_le_lintegral_enorm (μ := reference k B) fun x => f (cloud x))

variable {a : Params} {U : Correction} {p : Period} {ν : Channel}
  {j : ℕ} {z : Plane} {C : Cloud} {f : Patch}

theorem Zn_domain :
    let r := run a U
    r.Zn j p ν = integrate (a.topBit j+1) p.domain
      (fun A => ENNReal.ofReal (newDensity r j p ν A)) := by
  intro r
  let g := fun A => ENNReal.ofReal (newDensity r j p ν A)
  change integrate (a.topBit j+1) (r.polygon j p ν) g = integrate (a.topBit j+1) p.domain g
  apply le_antisymm
  · apply mass_cut
    intro A
    split
    · exact le_rfl
    next h =>
      have out : ¬ ∀ x ∈ A, x.1 ∈ r.polygon j p ν := fun e => h fun x hx => (e x hx).1
      unfold g r
      rw [new_inside A out,ENNReal.ofReal_zero]
  apply mass_cut
  intro A
  split
  · exact le_rfl
  next h =>
    unfold g r
    rw [new_inside A h,ENNReal.ofReal_zero]

lemma normalizer_real {u : Map} (h : Measurable fun x : Sample (a.topBit j+1) =>
    integrand (run a U) j p z C f (cloud x) u) :
    normalizer (run a U) j p z C f u =
      ∫ x, integrand (run a U) j p z C f (cloud x) u ∂reference (a.topBit j+1) p.domain := by
  rw [normalizer,Zn_domain]
  exact (reference_real (f := fun A => integrand (run a U) j p z C f A u)
    density_nn h).symm

end Orient.Swap.Jet
