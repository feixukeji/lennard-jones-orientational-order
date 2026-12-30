import Order.VolumePointwise
import Order.VolumeSource

/-! Integrate on the common marked sample space, with the sum of the
two physical majorants. Only after this step do we integrate in the
centre and estimate the parts outside the common disc. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.Jet Thin

namespace Side

lemma combine {α ι : Type} [MeasurableSpace α] {μ : Measure α} {I : Finset ι}
    {G H W V : ι → α → ℝ} {s δ K T : ℝ}
    (ig : ∀ i, Integrable (G i) μ ∧ Integrable (W i) μ)
    (ih : ∀ i, Integrable (H i) μ ∧ Integrable (V i) μ)
    (wg : (∑ i ∈ I, ∫ q, W i q ∂μ) ≤ Flow.chargeCount * δ)
    (wh : (∑ i ∈ I, ∫ q, V i q ∂μ) ≤ Flow.chargeCount * δ)
    (tn : 0 ≤ T)
    (point : ∀ i ∈ I, ∀ᵐ q ∂μ,
      s * (G i q - H i q) ≤ 64 * K^6 * (W i q + V i q) * T) :
    s * ((∑ i ∈ I, ∫ q, G i q ∂μ) - (∑ i ∈ I, ∫ q, H i q ∂μ)) ≤
      (128*Flow.chargeCount) * K^6 * δ * T := by
  have each (i) (hi : i ∈ I) :
      s * ((∫ q, G i q ∂μ) - ∫ q, H i q ∂μ) ≤
        64 * K^6 * ((∫ q, W i q ∂μ) + ∫ q, V i q ∂μ) * T := by
    have a := integral_mono_ae (((ig i).1.sub (ih i).1).const_mul s)
      ((((ig i).2.add (ih i).2).const_mul (64*K^6)).mul_const T) (point i hi)
    simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul,integral_mul_const,
      integral_add (ig i).2 (ih i).2,integral_sub (ig i).1 (ih i).1] at a
    exact a
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add wg wh) (by positivity : 0 ≤ 64*K^6)) tn).trans_eq
    (by ring)

open Aligned in
lemma paired {r : Run} {j : ℕ} {d : Disc} {t Q B : ℝ}
    (rates : matchingRates r j) (energy : volumeEnergy r j)
    (hp : r.a.radius j ≤ d.p.L) (hq : r.a.radius j ≤ d.q.L) (η : 0 < r.a.η)
    (left : decomposes r j d.p t) (right : decomposes r j d.q t)
    (lp : Source.Data r j d.p t Q) (rp : Source.Data r j d.q t Q)
    (ht : t ∈ Icc (0:ℝ) 1) (bn : 0 ≤ B) (ctl : control r j d (r.flow j t) B)
    {k : ℕ} {x : Args k} {σ : Fin k → Bits} {o : Op k} (ok : admissible r j d x σ o)
    {sign : ℝ} (hs : |sign| = 1) {u : Plane} (hu : u ∈ common r.a j d) :
    sign * (Flow.atCentre r j d.p t x σ [o] (d.p.wrap u) -
      Flow.atCentre r j d.q t (d.e ∘ x) σ [o] (d.q.wrap (d.e u))) ≤
      (128*Flow.chargeCount) * (Flow.factor r.a)^6 * r.a.δ j * compareCharge r j d t B sign x σ o u := by
  obtain ⟨b,he⟩ := isometry_handed d.e
  have lx : x ∈ SectorSpace.domain r d.p k := Gas.near_sep d.left ok.1 ok.2.1
  have rx : d.e ∘ x ∈ SectorSpace.domain r d.q k :=
    Gas.near_sep d.right (Compare.right_ball ok) (Compare.right_sep ok)
  obtain ⟨ig,eg,wg⟩ := integrals lp left d.left ok hu ident false lx
  obtain ⟨ih,eh,wh⟩ := integrals rp right (large_right d) ok hu d.e b rx
  change sign * (Flow.atCentre r j d.p t (ident ∘ x) σ [o] (d.p.wrap (ident u)) - _) ≤ _
  rw [eg,eh]
  refine combine ig ih wg wh (charge_nn bn (gap_nn ctl ok hs) u) fun i m => ?_
  filter_upwards [Samples.ae_confined (r.a.topBit j+1)
    (measurableSet_closedBall (x := u) (ε := nearRadius r.a j))] with v ha
  exact pointwise rates energy hp hq he η lp.sc.rn lp.sc.bn left right ht bn ctl ok hu hs
    (Flow.mem_indices.mp m) ha

end Side

theorem common_centres : Uniform D fun r _ =>
    ∀ j, r.Input j → centreSource r j (128*Flow.chargeCount) := by
  intro w
  obtain ⟨Q,_,data⟩ := Source.periods w
  filter_upwards [data,Side.split_periods w,matching_rates w,volume_energy w] with a h s m e
  intro n v c U hu j hi d hp hq t ht B bn ctl k x σ o ok sign hs u du
  exact Side.paired (m n v c U hu j hi) (e n v c U hu j hi) hp hq v.2.2.1
    (s n v c U hu j hi d.p hp t ht) (s n v c U hu j hi d.q hq t ht)
    (h n v c U hu j hi d.p hp t ht) (h n v c U hu j hi d.q hq t ht)
    ht bn ctl ok hs du

theorem volume_sources : Uniform D fun r _ => ∀ j, r.Input j → volumeSource r j := by
  intro w
  have one : 1 ≤ 128 * Flow.chargeCount := by
    unfold Flow.chargeCount
    have h : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    linarith
  filter_upwards [common_centres w,volume_of_centres w _ one] with a centres source
  exact fun n v c U hu j hi => source n v c U hu j hi (centres n v c U hu j hi)

end Orient.Evo.Volume
