import Order.TrialBase
import Order.SourceCount
import Order.PeriodicLabels
import Order.SeamIntegration
import Order.OldLawEntropy
import Orient.Vib.Ideal

noncomputable section
open LJ MeasureTheory Real Filter
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

theorem old_law (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ ν, (run a U).ChannelOK j p ν →
      0 < (run a U).Zo j p ν →
    ∀ q, (run a U).reference j q → q.angle = (run a U).fitAngle j p ν →
    let r := run a U
    0 ≤ size a j ∧ 16*a.scale j ≤ a.R j ∧
    (∀ o t, MeasurableSet (seamEvent r j p q ν o t) ∧ Measurable (seamCost r j p q ν o t)) ∧
    (∃ b : ℝ, ∀ e : Seam, b ≤ trialCost r j p q ν e) ∧
    seamMass r j p q ν false false ≤ r.Zn j p ν ∧
    seamMass r j p q ν true true ≤ r.Zot j p q ν ∧
    ∃ X : SeamLaw r j p q ν true false, logZ (r.Zo j p ν) ≤ X.score ∧
      ∀ᵐ z ∂X.law, initialSource r j p ν (seamRead r j p q ν true false z) := by
  filter_upwards [End.seam_context w,End.periodic_weight w,fill_size w,edge_scale w,
    spoke_scale w,pin_scale w,refill_scale w,Vib.margins w] with a ctx per fill edge sc ps rs margin
  intro num valid cold U hu j hi sp p hp ν ok pos q ref ang r
  obtain ⟨c,scale⟩ := ctx num valid cold U j sp p q hp ref ν ang pos
  have ht := scale.2.1.1
  have m : Vib.Margin a (r.spacing j) :=
    margin valid cold _ ⟨r.tRef j,(sp.1 j le_rfl).1,rfl⟩
  have nn : 0 ≤ size a j := by
    have cp := zero_lt_one.trans_le num.big
    unfold size
    positivity
  have active : 16*a.scale j ≤ a.R j := by have := c.active; omega
  have meas := seam_meas c ht hi m
  obtain ⟨b,lower⟩ := trial_lower c rs hi (per num valid cold U hu j hi sp p q ν ref ang)
  obtain ⟨L,_,reg,_⟩ := (Vib.zero_input (r := r) valid hi j le_rfl).1
  have integral := seam_integration c ht hi m reg
  have source : r.Zo j p ν ≤ seamMass r j p q ν true false :=
    (source_count c ok (fill num valid U j sp) (edge _ (sp.1 j le_rfl).1)).trans_eq
      (integral true false).symm
  refine ⟨nn,active,meas,⟨b,lower⟩,
    (integral false false).trans_le (refill_count c sc),
    (integral true true).trans_le (periodic_count c ps),?_⟩
  exact OldLaw.normalize pos source (meas true false).1 (meas true false).2
    (OldLaw.event_finite nn U p q ν) lower

end Orient.Swap.Str
