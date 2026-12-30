import Order.TrialMeasWeights

/-! Combine the support tests and restrict the logarithmic weight to the
accepted seams before extending it by zero. -/
noncomputable section
open LJ LJ.Local MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str.Trial
open Concrete Evo.Dyn

variable {α : Type} [MeasurableSpace α] {C : α → Cloud} {X : α → Patch} {e : α → Seam}
  {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {L : ℝ}

lemma seam_meas (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000) (hi : (run a U).Input j)
    (m : Vib.Margin a ((run a U).spacing j)) (reg : Regular a.η L ((run a U).zeroBit j))
    (o t : Bool) (core : Many C) (f : Measurable X)
    (d : Many fun i => (outputSeam (run a U) j p q ν o t (C i) (X i)).physical) :
    MeasurableSet {i | outputSeam (run a U) j p q ν o t (C i) (X i) ∈ (run a U).seams j p ν} := by
  let r := run a U
  let A := fun i => (outputSeam r j p q ν o t (C i) (X i)).physical
  let b := torus a j (r.spacing j) p ν
  have tor : b = q := torus_eq (r := r) (p := p) (ν := ν) c.ref c.angle_eq
  have sew := sewing_meas a j (r.spacing j) p ν o t d core f
  have rest : MeasurableSet {i | if t then
      if o then r.sectorOK j b (A i) ∧ r.bad j b (A i) ∧ 0 < r.W j b (A i)
      else r.complete j (r.spacing j) (a.M j) (Run.periodField (a.M j) (X i)) ≠ ⊤
    else 0 < r.gamma j p ν (A i) ∧
      (if o then 0 < r.old j p ν (A i) else r.refill j p ν (A i) = 1)} := by
    rw [tor]
    cases t
    · exact prescribed_meas c ht o d
    cases o
    · exact (measurableSet_eq_fun (complete_meas m reg f) (measurable_const (a := ⊤))).compl
    exact defect_meas c ht hi d
  let V := supplied (a.R j) o t
  exact sew.inter ((fixed_pred (V.card = V.card)).inter rest)

private lemma on_support (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000)
    (hi : (run a U).Input j) (m : Vib.Margin a ((run a U).spacing j))
    (reg : Regular a.η L ((run a U).zeroBit j)) (o t : Bool)
    (ho : ∀ i, (e i).oldCore = o) (hp : ∀ i, (e i).periodic = t)
    (d : Many fun i => (e i).physical) (f : Measurable fun i => (e i).field)
    (he : ∀ i, e i ∈ (run a U).seams j p ν) :
    Measurable fun i => (run a U).logWeight j p q ν (e i) := by
  let r := run a U
  have card (i) : (e i).supplied = (supplied (a.R j) o t).card := by
    rw [← ho i,← hp i]
    exact (he i).2.1
  have pin := (pin_meas (a.R j) (a.M j)).comp (period_meas _ f)
  cases t with
  | false =>
    have loc := local_meas c hi d fun i => (End.prescribed (he i) (hp i)).1
    simp only [Run.logWeight,hp,Bool.false_eq_true,↓reduceIte,card]
    exact ((Trial.gamma_meas c ht d).log.add loc).sub_const _
  | true =>
    cases o with
    | false =>
      simp only [Run.logWeight,hp,ho,Bool.false_eq_true,↓reduceIte]
      exact (measurable_const.sub (complete_meas m reg f).ennreal_toReal).sub pin
    | true =>
      have tor : torus a j (r.spacing j) p ν = q :=
        torus_eq (r := r) (p := p) (ν := ν) c.ref c.angle_eq
      have ok (i) : r.sectorOK j q (e i).physical := by
        have h := (he i).2.2
        simp only [hp,ho,↓reduceIte] at h
        rw [← tor]
        exact h.1
      simp only [Run.logWeight,hp,ho,↓reduceIte,card]
      exact ((Trial.weight_meas c ht hi d ok).log.sub pin).sub_const _

lemma cost_meas (c : End.Context a U j p q ν) (ht : a.τ ≤ 1/1000) (hi : (run a U).Input j)
    (m : Vib.Margin a ((run a U).spacing j)) (reg : Regular a.η L ((run a U).zeroBit j))
    (o t : Bool) (ho : ∀ i, (e i).oldCore = o) (hp : ∀ i, (e i).periodic = t)
    (d : Many fun i => (e i).physical) (f : Measurable fun i => (e i).field)
    (s : MeasurableSet {i | e i ∈ (run a U).seams j p ν}) :
    Measurable fun i => if e i ∈ (run a U).seams j p ν then
      -(run a U).logWeight j p q ν (e i) else 0 := by
  let D := {i | e i ∈ (run a U).seams j p ν}
  have h := on_support (e := fun i : D => e i.val) c ht hi m reg o t
    (fun i => ho i.val) (fun i => hp i.val) (d.comp measurable_subtype_coe)
    (f.comp measurable_subtype_coe) (fun i => i.property)
  exact masked_measurable s (f := fun i => -(run a U).logWeight j p q ν (e i)) h.neg

end Orient.Swap.Str.Trial
