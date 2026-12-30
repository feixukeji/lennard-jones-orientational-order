import Orient.Swap.Str.Periodic
import Orient.Swap.Str.Selection
import Orient.Swap.Str.Sample

/-! §7. Concrete channel interface for the two strip coordinate systems. -/
noncomputable section
open Filter Set Orient.Concrete
open scoped ENNReal
namespace Orient.Swap.Str

def Prepared (r : Run) (j : ℕ) :=
  ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → 0 < r.Zo j p ν →
    ∀ q, r.reference j q → q.angle = r.fitAngle j p ν → r.Split j p q ν →
      Data r j p q ν

theorem estimates (mt : MidpointTransport)
    (h : Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j →
      FreeEnergy r j → r.Four j → Persists r j → Prepared r j) :
    Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j →
      FreeEnergy r j → r.Four j → StripEstimates r j := by
  intro w
  have threshold : ∀ᶠ a in table w, 11616*a.C ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => .of_forall fun f => ?_
    exact (eventually_ge_atTop (11616*f 23)).mono fun _ hb _ _ => hb
  filter_upwards [h w,persists w,available w,pin_scale w,threshold] with a layer retain avail pin hb
  intro n v cold U hu j hi sp gates fe four p hp ν ok pos q ref ha split
  let r := run a U
  have data := layer n v cold U hu j hi sp gates fe four (retain n v cold U hu j sp)
    p hp ν ok pos q ref ha split
  obtain ⟨_,fn,_,_,sel⟩ := four p hp ν ok
  have upper := ((sel pos).2.2 q ref ha).2.2
  have hq : a.η ≤ q.L := by
    rw [show q.L = a.M j*r.spacing j from ref]
    exact (pin.1.trans (le_add_of_nonneg_left (Nat.cast_nonneg j))).trans
      (cold.2.2.2.2.2.2.2.2.2 j _ (sp.1 j le_rfl).1)
  have hl : a.minL j ≤ q.L := by
    rw [show q.L = a.M j*r.spacing j from ref]
    obtain ⟨base,prev⟩ := avail j _ (sp.1 j le_rfl).1
    cases j with
    | zero => exact base
    | succ i => exact prev i (Nat.lt_succ_self _)
  have fo : r.Zot j p q ν ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (bad_finite v cold hi hl hq)) upper
  exact steps mt n hb fn fo data

end Orient.Swap.Str

namespace Orient.Swap

theorem exchanges_of_prepared
    (h : BrascampLieb → Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j →
      Gates r j → FreeEnergy r j → r.Four j → Str.Persists r j → Str.Prepared r j) :
    Exchanges D := exchanges_of_estimates fun bl mt => Str.estimates mt (h bl)

def PhysicalTrials : Prop :=
  BrascampLieb → Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j → Gates r j →
    FreeEnergy r j → r.Four j → Str.Persists r j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, r.ChannelOK j p ν → 0 < r.Zo j p ν →
      ∀ q, r.reference j q → q.angle = r.fitAngle j p ν → r.Split j p q ν →
        Str.Trials r j p q ν

theorem exchanges_of_trials (h : PhysicalTrials) : Exchanges D := by
  apply exchanges_of_prepared
  intro bl w
  filter_upwards [h bl w,Str.ready w,Str.allowance w,budget w] with a t rd al b
  intro n v cold U hu j hi sp g fe four persist p hp ν ok pos q ref ang split
  exact Str.data_of_trials v cold al (rd n) b
    (t n v cold U hu j hi sp g fe four persist p hp ν ok pos q ref ang split)

end Orient.Swap
