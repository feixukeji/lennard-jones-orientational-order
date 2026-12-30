import Orient.Thin.KernelBounds
import Orient.Thin.Coupling

/-! The log correction is smooth on every separated periodic sector.
Constants in the differentiation majorants may depend on the sector. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal ContDiff
namespace Orient.Thin

variable {p : Period} {β η : ℝ} {k : ℕ}

lemma raw_moment (w : Window) (hp : 4 < p.L) (hb : 0 < β) (μ a : ℝ) :
    Integrable (fun T => Real.exp (a * size p T)) (p.raw w.m w.n β μ) := by
  have hm : Measurable fun T => Real.exp (a * size p T) :=
    (measurable_of_countable (fun j : ℕ => Real.exp (a*j))).comp (sites_card p measurable_id)
  have hn : 2 < w.n := by linarith [w.hn]
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp ?_
  have h := p.raw_finite hp hn w.hm hb (μ+a/β)
  rw [Period.raw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [Period.raw,lintegral_withDensity_eq_lintegral_mul _
    (p.measurable_weight hn w.hm β μ).ennreal_ofReal hm.ennreal_ofReal]
  refine ne_top_of_le_ne_top h (lintegral_mono fun T => le_of_eq ?_)
  have hc : size p T = (p.central T).ncard :=
    (Set.ncard_eq_toFinset_card _ (p.central_finite T)).symm
  simp only [Pi.mul_apply,hc,Period.weight,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 2; field_simp; ring

lemma kernel_integrable (w : Window) (hp : 4 < p.L) (hb : 0 < β) (hη : 0 < η)
    (hη' : 4*η < p.L) (μ : ℝ) (A : Finset (Fin k)) {x : Fin k → Plane}
    (hx : x ∈ sectorSet η p k) : Integrable (kernel w β η p A x) (p.raw w.m w.n β μ) := by
  obtain ⟨a,h⟩ := kernel_bound w hp hb hη hη' A 0
  refine (raw_moment w hp hb μ a).mono' (kernel_meas w hp hb η A x).aestronglyMeasurable
    (Eventually.of_forall fun T => ?_)
  simpa only [norm_iteratedFDeriv_zero] using h T x hx

lemma part_toReal (w : Window) (hp : 4 < p.L) (hb : 0 < β) (hη : 0 < η) (μ : ℝ)
    (A : Finset (Fin k)) {x : Fin k → Plane} (hx : x ∈ sectorSet η p k) :
    (part w β μ η p (labelled p x A)).toReal =
      ∫ T, kernel w β η p A x T ∂p.raw w.m w.n β μ := by
  rw [part_eq_integral w hp hb μ η (separated_nearby hη hx).self_of_nhds,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (kernel_nonneg w β η p A x))
      (kernel_meas w hp hb η A x).aestronglyMeasurable]

lemma part_smooth (w : Window) (hp : 4 < p.L) (hb : 0 < β) (hη : 0 < η)
    (hη' : 4*η < p.L) (μ : ℝ) (A : Finset (Fin k)) :
    ContDiffOn ℝ ∞ (fun x => (part w β μ η p (labelled p x A)).toReal) (sectorSet η p k) := by
  refine (smooth_integral_on (f := kernel w β η p A) (μ := p.raw w.m w.n β μ)
    (sector_open η p k) (fun x _ => (kernel_meas w hp hb η A x).aestronglyMeasurable)
    (Eventually.of_forall (kernel_smooth w hp hb hη hη' A)) ?_).congr
      (fun x hx => part_toReal w hp hb hη μ A hx)
  intro j
  obtain ⟨a,h⟩ := kernel_bound w hp hb hη hη' A j
  exact ⟨_,raw_moment w hp hb μ a,Eventually.of_forall h⟩

theorem sector_smooth (w : Window) (hp : 4 < p.L) (hb : 0 < β) (hη : 0 < η)
    (hη' : 4*η < p.L) (μ : ℝ) (V : Config → ℝ) (σ : Fin k → Bits)
    (A : Finset (Fin k)) {x : Fin k → Plane} (hx : ∀ i j, i ≠ j → η < d p (x i) (x j)) :
    ContDiffAt ℝ ∞ (fun z => sector (some p) (correction w β μ η V) σ z A) x := by
  have hi := (separated_nearby hη hx).self_of_nhds
  have ht : part w β μ η p (labelled p x A) ≠ ⊤ := by
    rw [part_eq_integral w hp hb μ η hi]
    exact (lintegral_ofReal_ne_top_iff_integrable (kernel_meas w hp hb η A x).aestronglyMeasurable
      (Eventually.of_forall (kernel_nonneg w β η p A x))).mpr
        (kernel_integrable w hp hb hη hη' μ A hx)
  have hpos := ENNReal.toReal_pos
    (one_pos.trans_le (part_ge_one w β μ η p (labelled p x A))).ne' ht
  have he : (fun z => sector (some p) (correction w β μ η V) σ z A) =
      fun z => Real.log (part w β μ η p (labelled p z A)).toReal := by
    funext z
    rw [sector,correction,sector_points]
  rw [he]
  exact ((part_smooth w hp hb hη hη' μ A).contDiffAt
    ((sector_open η p k).mem_nhds hx)).log hpos.ne'

def PlaneRegular (η : ℝ) (V : Config → ℝ) : Prop :=
  V emp = 0 ∧
  (∀ X : Cloud, separated none η X → ∀ f : Plane ≃ᵢ Plane,
    V (points (X.image fun a => (f a.1,a.2))) = V (points X)) ∧
  ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
    (∀ i j, i ≠ j → η < ‖x i-x j‖) →
    ContDiffAt ℝ 6 (fun z : Fin k → Plane =>
      V (points (Finset.univ.image fun i => (z i,σ i)))) x

theorem regular (w : Window) (hb : 0 < β) (hη : 0 < η) (hη' : η ≤ 1)
    (μ : ℝ) {L : ℝ} (hL : 5 ≤ L) {V : Config → ℝ} (hv : PlaneRegular η V) :
    Regular η L (correction w β μ η V) := by
  refine ⟨correction_empty w β μ η V hv.1,hv.2.1,?_⟩
  intro q hq k x σ hx
  cases q with
  | none => exact hv.2.2 k x σ hx
  | some p =>
    have hp := hq p rfl
    exact (sector_smooth w (by linarith : 4 < p.L) hb hη (by linarith)
      μ V σ Finset.univ hx).of_le (by simp)

lemma planeRegular_zero (η : ℝ) : PlaneRegular η (fun _ => 0) :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ _ _ => contDiffAt_const⟩

end Orient.Thin
