import Order.SeamOutput
import Orient.Evo.Dyn.LawMeas
import Orient.Evo.Dyn.Test
import Orient.Vib.Mass
import Order.TrialMeasWitness
import Order.TrialMeasSupport
import Order.TrialMeasBounds

noncomputable section
open LJ LJ.Local MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def trialCost (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (e : Seam) :=
  if e ∈ r.seams j p ν then -r.logWeight j p q ν e else 0

def initialSource (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  e ∈ r.seams j p ν ∧ e.oldCore = true ∧ e.periodic = false ∧
  (∀ b ∈ e.core, ∀ k ∈ b.2, k ≤ r.a.topBit j) ∧
  ∃ F, Source r.a j r.spacing p ν e.physical F ∧ e.field = field r.a j (r.spacing j) p ν F

def finalRefill (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  e ∈ r.seams j p ν ∧ e.oldCore = false ∧ e.periodic = false ∧
  ∃ F ∈ completions r.a j p ν e.physical false,
    refillTerm r.a r.spacing j p ν e.physical F = 1 ∧
    ∀ v, rad v < 5*r.a.R j → F v = physical r.a j (r.spacing j) p ν e.field v

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}

theorem trial_meas {α : Type} [MeasurableSpace α] {C : α → Cloud} {X : α → Patch}
    (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000) (hi : (run a U).Input j)
    (m : Vib.Margin a ((run a U).spacing j))
    {L : ℝ} (reg : Regular a.η L ((run a U).zeroBit j))
    (o t : Bool) (core : Evo.Dyn.Many C) (field' : Measurable X) :
    let r := run a U
    let e := fun b => outputSeam r j p q ν o t (C b) (X b)
    Evo.Dyn.Many (fun b => (e b).physical) ∧
    MeasurableSet {b | e b ∈ r.seams j p ν} ∧
    Measurable (fun b => trialCost r j p q ν (e b)) ∧
    MeasurableSet {b | initialSource r j p ν (e b)} ∧
    MeasurableSet {b | finalRefill r j p ν (e b)} := by
  intro r e
  have d : Evo.Dyn.Many fun b => (e b).physical := Trial.output_many r j p q ν o t core field'
  have s : MeasurableSet {b | e b ∈ r.seams j p ν} :=
    Trial.seam_meas c ht hi m reg o t core field' d
  refine ⟨d,s,Trial.cost_meas (e := e) c ht hi m reg o t (fun _ => rfl) (fun _ => rfl)
    d field' s,?_,?_⟩
  · exact s.inter ((Evo.Dyn.fixed_pred (o = true)).inter
      ((Evo.Dyn.fixed_pred (t = false)).inter ((Evo.Dyn.marks_le_meas (a.topBit j) core).inter
        (Trial.source_meas a j r.spacing p ν d field'))))
  exact s.inter ((Evo.Dyn.fixed_pred (o = false)).inter
    ((Evo.Dyn.fixed_pred (t = false)).inter (Trial.refill_witness_meas a j r.spacing p ν d field')))

theorem trial_lower (c : End.Context a U j p q ν) (rs : RefillScale a)
    (hi : (run a U).Input j) (ref : End.referenceSeam (run a U) j p q ν) :
    let r := run a U
    ∃ b : ℝ, ∀ e : Seam, b ≤ trialCost r j p q ν e := by
  intro r
  obtain ⟨b,h⟩ := Trial.lower c rs hi ref
  refine ⟨min b 0,fun e => ?_⟩
  unfold trialCost
  split
  next he => exact (min_le_left _ _).trans (h e he)
  exact min_le_right _ _

end Orient.Swap.Str
