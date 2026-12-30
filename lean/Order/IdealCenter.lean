import Orient.Vib.Fin.Homogeneous
import Orient.Vib.Pin
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
open LJ LJ.Local Finset MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

private lemma reflect_volume {M : ℕ} {Q : Finset (Vib.Sites M)} (hq : Q.Nonempty) :
    MeasurePreserving (Vib.reflect Q) volume volume := by
  have m := (Vib.reflect Q).continuous_of_finiteDimensional.measurable
  refine ⟨m, ?_⟩
  ext S hs
  rw [Measure.map_apply m hs, ← lintegral_indicator_one (m hs), ← lintegral_indicator_one hs]
  exact (Vib.lintegral_reflect volume _ (Vib.reflect_twice hq) (S.indicator 1)).symm

private lemma pin_transport {M : ℕ} {T : Field M → Field M} {f g : Field M → ℝ≥0∞}
    (mp : MeasurePreserving T volume volume) (mg : Measurable g) (eq : ∀ u, g (T u) = f u) :
    MeasurePreserving T (volume.withDensity f) (volume.withDensity g) := by
  refine ⟨mp.measurable, ?_⟩
  ext S hs
  rw [Measure.map_apply mp.measurable hs, withDensity_apply _ (mp.measurable hs),
    withDensity_apply _ hs, ← mp.setLIntegral_comp_preimage hs mg]
  simp only [eq]

theorem pin_center {M : ℕ} {P : Finset (Vib.Sites M)} (hp : P.Nonempty)
    {w : Field M → ℝ≥0∞} (mw : Measurable w) (h : 0 < M)
    (uniform : ∀ u d, w (Vib.shift u d) = w u)
    (sites : ∀ v u, w (Vib.FinVol.move h v u) = w u) :
    let μ := (volume : Measure (Field M)).withDensity
      (fun u => w u * ENNReal.ofReal (exp (-‖Vib.mean P u‖^2/2)))
    (∀ i, Integrable (fun u => u i) μ) → ∀ i, (∫ u, u i ∂μ) = 0 := by
  intro μ hi
  have hu : (univ : Finset (Vib.Sites M)).Nonempty := hp.mono (subset_univ _)
  let g := fun u : Field M => w u * ENNReal.ofReal (exp (-‖Vib.mean univ u‖^2/2))
  let ν := volume.withDensity g
  have mg : Measurable g := by
    have cm := (Vib.mean (univ : Finset (Vib.Sites M))).continuous_of_finiteDimensional
    exact mw.mul (((cm.norm.pow 2).neg.div_const 2).rexp.measurable.ennreal_ofReal)
  have swap : MeasurePreserving (Vib.reflect P) μ ν := by
    refine pin_transport (reflect_volume hp) mg fun u => ?_
    have e := Vib.reflected_mean hp (Vib.reflect P u)
    rw [Vib.reflect_twice hp u] at e
    have same : w (Vib.reflect P u) = w u := uniform _ _
    simp only [g, same, e, norm_neg]
  -- Linear observations of the new law are determined by the reflected integral.
  let b := Vib.reflect P (∫ u, u ∂μ)
  have int : Integrable (fun u => u) μ := Integrable.of_eval hi
  have read (A : Field M →L[ℝ] Plane) : (∫ u, A u ∂ν) = A b := by
    rw [← swap.map_eq, integral_map swap.measurable.aemeasurable
      A.continuous.measurable.aestronglyMeasurable]
    exact (A.comp (Vib.reflect P).toContinuousLinearMap).integral_comp_comm int
  have invariant {T : Field M → Field M} (mp : MeasurePreserving T volume volume)
      (e : ∀ u, g (T u) = g u) (A : Field M →L[ℝ] Plane) :
      (∫ u, A (T u) ∂ν) = A b := by
    have pres : MeasurePreserving T ν ν := pin_transport mp mg e
    rw [← integral_map pres.measurable.aemeasurable A.continuous.measurable.aestronglyMeasurable,
      pres.map_eq, read]
  have same (i j : Vib.Sites M) : b j = b i := by
    obtain ⟨v, hv⟩ := Vib.FinVol.transitive h i j
    have e (u : Field M) : g (Vib.FinVol.move h v u) = g u := by
      have avg : Vib.mean univ (Vib.FinVol.move h v u) = Vib.mean univ u :=
        congrArg (((univ : Finset (Vib.Sites M)).card:ℝ)⁻¹ • ·)
          (Equiv.sum_comp (Vib.FinVol.translation h v) u)
      simp only [g, sites, avg]
    have site (k : Vib.Sites M) : (∫ u, u k ∂ν) = b k := read (ContinuousLinearMap.proj k)
    have rel : (∫ u, u (Vib.FinVol.translation h v i) ∂ν) = b i :=
      invariant (Vib.FinVol.move_volume h v) e (ContinuousLinearMap.proj i)
    rwa [hv, site] at rel
  have zero : Vib.mean univ b = 0 := by
    have e (u : Field M) : g (Vib.reflect univ u) = g u := by
      have same : w (Vib.reflect univ u) = w u := uniform _ _
      simp only [g, same, Vib.reflected_mean hu, norm_neg]
    have avg : (∫ u, Vib.mean univ u ∂ν) = Vib.mean univ b :=
      read (Vib.mean univ).toContinuousLinearMap
    have flip : (∫ u, Vib.mean univ (Vib.reflect univ u) ∂ν) = Vib.mean univ b :=
      invariant (reflect_volume hu) e (Vib.mean univ).toContinuousLinearMap
    simp only [Vib.reflected_mean hu, integral_neg, avg] at flip
    have twice : (2:ℝ) • Vib.mean univ b = 0 := by
      rw [two_smul, ← eq_neg_iff_add_eq_zero, flip]
    exact (smul_eq_zero.mp twice).resolve_left (by norm_num)
  have bz : b = 0 := by
    funext i
    have const : b = Vib.shift 0 (b i) := by
      funext j
      simpa only [Vib.shift, Pi.zero_apply, zero_add] using same i j
    have e := congrArg (Vib.mean univ) const
    rw [zero, Vib.mean_shift hu, map_zero, zero_add] at e
    exact e.symm
  have center : (∫ u, u ∂μ) = 0 := (Vib.reflect_twice hp).injective (bz.trans (map_zero _).symm)
  intro i
  rw [← MeasureTheory.eval_integral (f := fun u => u) hi i, center, Pi.zero_apply]

end Orient.Swap.Str
