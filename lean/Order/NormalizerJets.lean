import Orient.Swap.Raw.Point
import Orient.Evo.Dyn.LawMeas
import Orient.Swap.Inflow
import Orient.Evo.Low.Trigger
import Order.NormalizerJetsBound
import Order.NormalizerJetsContinuous

noncomputable section
open LJ Set Filter MeasureTheory Topology
open scoped Classical ENNReal
namespace Orient.Swap.Jet
open Concrete

theorem normalizer_jets (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j → Gates (run a U) j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ z ∈ p.domain, ∀ d : ℕ,
    Pointwise (run a U) j d p z →
    ∀ X, (run a U).sectorOK j p X → ∀ C ⊆ X, ∀ f : (run a U).labels j C,
      ContinuousAt (normalizer (run a U) j p z C f.val) id ∧
        Differentiated (run a U) j d p z X C f.val := by
  filter_upwards [Evo.Low.fine_event w,refill_scale w] with a fine rs
  intro num valid cold U _ j hi _ _ p _ z _ d point X hx C sub f
  let r := run a U
  let k := a.topBit j+1
  let μ := reference k p.domain
  let W := integrand r j p z C f.val
  let Y := fun x : Sample k => W (cloud x)
  have : IsFiniteMeasure μ := reference_finite k (domain_finite p).ne
  have hr : 0 < a.R j := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one num j))
  have hc := sector_sub hx sub
  have m : Slices Y := Normalizer.slices valid fine.1 hi hr
  have eq : normalizer r j p z C f.val =ᶠ[𝓝 (id : Map)] fun u => ∫ x, Y x u ∂μ :=
    m.mono fun _ h => normalizer_real h
  obtain ⟨K,bound⟩ := Normalizer.uniform_here valid cold hi hr point hc f X
  have dom : Dom X 7 Y K := dom_of_here (bound.mono fun _ h x => h (cloud x))
  refine ⟨Normalizer.integral_continuous sub f m eq dom,?_⟩
  intro ops len mem
  obtain ⟨meas,deriv,smooth⟩ := integral_partials m eq dom ops len mem
  refine ⟨smooth,fun _ => ⟨?_,?_⟩⟩
  · have here := (point.near (X := X) valid.2.2.1 hc f).self_of_nhds
    exact fun A => ((here A).words ops len mem).1
  rw [deriv.eq_of_nhds]
  exact reference_abs (k := k) (B := p.domain) (f := fun A => Run.partials ops (W A) id)
    meas.self_of_nhds

end Orient.Swap.Jet
