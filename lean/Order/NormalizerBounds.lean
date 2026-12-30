import Order.NormalizerJets

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Jet
open Concrete

namespace Normalizer

private lemma integral_bound {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {X : Cloud} {k : ℕ} {K : ℝ} {w : α → Fun} {Z : Fun}
    (m : Slices w) (eq : Z =ᶠ[𝓝 (id : Map)] fun u => ∫ x, w x u ∂μ)
    (dom : Dom X k w K) :
    Bound X k Z (K * μ.real univ) := by
  apply Words.bound
  intro ops len mem
  obtain ⟨_,deriv,smooth⟩ := integral_partials m eq dom ops len mem
  refine ⟨?_,smooth⟩
  rw [deriv.eq_of_nhds,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all μ fun x => by
    rw [Real.norm_eq_abs]
    exact (dom ops len mem).1.self_of_nhds x)

-- On the fixed period domain the integrands agree for every further move,
-- so the full normalizer can be pulled back with the same rebase map.
private lemma rebase_eq {a : Params} {U : Correction} {j : ℕ} {p : Period} {C : Cloud} {u : Map}
    (ready : Ready p C u) (z : Plane) (f : (run a U).labels j C) :
    let r := run a U
    normalizer r j p z C f.val =
      normalizer r j p z (Run.move p u C) (relabel r j p f.val u) ∘ rebase p C u := by
  intro r
  funext v
  dsimp only [Function.comp_apply,normalizer]
  rw [Zn_domain,Zn_domain]
  exact congrArg ENNReal.toReal (congrArg (integrate (a.topBit j+1) p.domain)
    (funext fun A => congrArg ENNReal.ofReal (integrand_rebase ready z A f v)))

end Normalizer

theorem normalizer_bounds {a : Params} {U : Correction} {j d : ℕ} {p : Period}
    (v : a.Valid) (cold : a.Cold) (hi : (run a U).Input j) (hr : 0 < a.R j)
    (ht : a.τ ≤ 1/100)
    (point : ∀ z ∈ p.domain, ∀ C, (run a U).sectorOK j p C →
      ∀ f : (run a U).labels j C, ∀ A,
        let g := integrand (run a U) j p z C f.val A
        Here C id 8 g (loss (a.R j) d |g id| * |g id|)) :
    let r := run a U
    ∃ K : ℝ, 1 ≤ K ∧ ∀ C, r.sectorOK j p C → ∀ f : r.labels j C, ∀ X : Cloud,
      ∀ᶠ u in 𝓝 (id : Map), ∀ z ∈ p.domain,
        Here X u 8 (normalizer r j p z C f.val) K := by
  intro r
  let k := a.topBit j+1
  let μ := reference k p.domain
  have : IsFiniteMeasure μ := reference_finite k (domain_finite p).ne
  obtain ⟨M,hm⟩ := Normalizer.finite_density_bound v cold hi hr p
  obtain ⟨L,hl⟩ := Normalizer.finite_loss_bound (a.R j) d M
  have density (z) (hz : z ∈ p.domain) (C) (hc : r.sectorOK j p C)
      (f : r.labels j C) (A) : Here C id 8 (integrand r j p z C f.val A) L := by
    have nn : 0 ≤ integrand r j p z C f.val A id := density_nn A
    refine (point z hz C hc f A).weaken ?_
    rw [abs_of_nonneg nn]
    exact hl _ ⟨nn,hm _ A⟩
  have at_id (z) (hz : z ∈ p.domain) (C) (hc : r.sectorOK j p C) (f : r.labels j C) :
      Bound C 8 (normalizer r j p z C f.val) (L * μ.real univ) := by
    let w := fun x : Sample k => integrand r j p z C f.val (cloud x)
    have m : Slices w := Normalizer.slices v ht hi hr
    have eq : normalizer r j p z C f.val =ᶠ[𝓝 (id : Map)] fun u => ∫ x, w x u ∂μ :=
      m.mono fun _ h => normalizer_real h
    refine Normalizer.integral_bound m eq (dom_of_here ?_)
    filter_upwards [sector_near hc v.2.2.1] with u hu
    intro x
    let f' : r.labels j (Run.move p u C) := ⟨_,label_ready hu.1 f⟩
    have pull : w x = integrand r j p z (Run.move p u C) f'.val (cloud x) ∘ rebase p C u :=
      funext (integrand_rebase hu.1 z (cloud x) f)
    rw [pull]
    exact Here.pull hu.1 (density z hz _ hu.2 f' (cloud x))
  refine ⟨max 1 (L * μ.real univ),le_max_left ..,fun C hc f X => ?_⟩
  filter_upwards [sector_near hc v.2.2.1] with u hu
  intro z hz
  let f' : r.labels j (Run.move p u C) := ⟨_,label_ready hu.1 f⟩
  rw [Normalizer.rebase_eq hu.1 z f]
  exact Here.pull hu.1 ((at_id z hz _ hu.2 f').here.weaken (le_max_right ..))

end Orient.Swap.Jet
