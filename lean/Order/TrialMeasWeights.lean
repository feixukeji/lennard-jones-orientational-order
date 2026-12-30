import Order.TrialMeasCloud
import Order.IdealDensity
import Order.WeightMeas
import Orient.Evo.Dyn.LawMeas
import Orient.Evo.Dyn.Stage
import Orient.Evo.Dyn.Test
import Orient.Evo.Low.Labelled
import Orient.Vib.Mass

/-! Weight functions on their respective supports. Only the separated central
sector is used to evaluate the original periodic interaction. -/
noncomputable section
open LJ LJ.Local MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str.Trial
open Concrete Evo.Dyn

variable {α : Type} [MeasurableSpace α] {A : α → Cloud} {X : α → Patch}
  {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {L : ℝ}

lemma period_meas (M : ℕ) (m : Measurable X) :
    Measurable fun i => Run.periodField M (X i) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp m

lemma complete_meas (margin : Vib.Margin a ((run a U).spacing j))
    (reg : Regular a.η L ((run a U).zeroBit j)) (m : Measurable X) :
    Measurable fun i => (run a U).complete j ((run a U).spacing j) (a.M j)
      (Run.periodField (a.M j) (X i)) :=
  (Vib.energy_meas margin reg (a.topBit j) (a.M j)).comp (period_meas _ m)

lemma weight_meas (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000)
    (hi : (run a U).Input j) (d : Many A)
    (ok : ∀ i, (run a U).sectorOK j q (A i)) :
    Measurable fun i => (run a U).W j q (A i) := by
  let r := run a U
  have smooth := Rec.smooth_meas c.η hi (Evo.reference_minL c.avail c.spaced c.ref) d
  have eq : (fun i => r.smooth j q (A i)) = fun i => Rec.centralSmooth r j q (A i) :=
    funext fun i => (ite_eq_left ⟨(ok i).1,in_cell (ok i)⟩).symm
  have sm : Measurable fun i => r.smooth j q (A i) := eq.symm ▸ smooth
  have bits := bit_meas c.valid (by linarith only [ht]) U q
  exact (((chem_meas a U j q d).add sm).exp.mul (hard_meas q a.η d)).mul (bits_meas bits j d d)

lemma defect_meas (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000)
    (hi : (run a U).Input j) (d : Many A) :
    MeasurableSet {i | (run a U).sectorOK j q (A i) ∧ (run a U).bad j q (A i) ∧
      0 < (run a U).W j q (A i)} := by
  let r := run a U
  let D := {i | r.sectorOK j q (A i)}
  have bad : MeasurableSet {i | r.bad j q (A i)} := by
    simpa only [decide_eq_true_eq] using
      (measurableSet_eq_fun (bad_meas d q r j) (measurable_const (a := true)))
  have sub : Many fun i : D => A i.val := d.comp measurable_subtype_coe
  exact restrict_meas (sector_meas r j q d)
    ((measurable_subtype_coe bad).inter (measurableSet_lt measurable_const
      (weight_meas c ht hi sub fun i => i.property)))

lemma gamma_meas (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000) (d : Many A) :
    Measurable fun i => (run a U).gamma j p ν (A i) :=
  Evo.Dyn.gamma_meas (bit_meas c.valid (by linarith only [ht]) U p) j (fun _ => ν.1)
    (measurable_const (a := ν.2.2)) (Many.const ν.2.1) d

lemma local_meas (c : End.Context a U j p q ν) (hi : (run a U).Input j) (d : Many A)
    (sep : ∀ i, separated p a.η (ν.2.1 ∪ A i)) :
    Measurable fun i => (run a U).localH j p ν (A i) := by
  let r := run a U
  have eq : (fun i => r.localH j p ν (A i)) =
      fun i => localH a (fun k => clipped a (r.U k)) j p ν (A i) :=
    funext fun i => local_clip c.η c.Rpos (sep i) r.U ν.2.2 ν.1
  rw [eq]
  exact clipped_meas (a := a) (W := r.U) (hi.1 j le_rfl).1 p
    (measurable_const (a := ν.1)) (Many.const ν.2.1) (fun _ => ν.2.2) d

lemma prescribed_meas (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000) (o : Bool)
    (d : Many A) :
    let r := run a U
    MeasurableSet {i | 0 < r.gamma j p ν (A i) ∧
      (if o then 0 < r.old j p ν (A i) else r.refill j p ν (A i) = 1)} := by
  intro r
  refine (measurableSet_lt measurable_const (gamma_meas c ht d)).inter ?_
  cases o
  · exact measurableSet_eq_fun (selection_meas a r.spacing j p false
      (measurable_const (a := ν.1)) (Many.const ν.2.1) (measurable_const (a := ν.2.2)) d)
      (measurable_const (a := (1:ℝ)))
  exact measurableSet_lt measurable_const (old_meas a r.spacing j p
    (measurable_const (a := ν.1)) (Many.const ν.2.1) (measurable_const (a := ν.2.2)) d)

end Orient.Swap.Str.Trial
