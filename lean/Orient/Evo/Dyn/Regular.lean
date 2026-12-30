import Orient.Evo.Dyn.Geometry
import Orient.Evo.Dyn.Thin

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {C : α → Cloud}
  {η L : ℝ} {U : Correction} {p : Option Period}

def allowedSet (η : ℝ) (p : Option Period) (n : ℕ) :=
  {x : Fin n → Plane | ∀ i j, i ≠ j → η < sepDist p (x i) (x j)}

lemma measurable_allowed (η : ℝ) (p : Option Period) (n : ℕ) :
    MeasurableSet (allowedSet η p n) :=
  all_meas fun i => all_meas fun j => (fixed_pred _).imp
    (measurableSet_lt measurable_const (sep_meas p (measurable_pi_apply i) (measurable_pi_apply j)))

def inCell (p : Option Period) (X : Cloud) :=
  ∀ q : Period, p = some q → ∀ x ∈ X, x.1 ∈ q.domain

def safe (p : Option Period) (η : ℝ) (U : Correction) (X : Cloud) :=
  if separated p η X ∧ inCell p X then U p X else 0

lemma safe_meas (h : Regular η L U) (hp : ∀ q, p = some q → L ≤ q.L)
    (m : Many C) : Measurable fun a => safe p η U (C a) := by
  have mc : MeasurableSet {a | inCell p (C a)} := by
    cases p with
    | none => simp [inCell]
    | some q =>
      simp only [inCell,Option.some.injEq,forall_eq']
      exact domain_meas _ m
  let D := {a | separated p η (C a) ∧ inCell p (C a)}
  have md : MeasurableSet D := (separated_meas _ _ m).inter mc
  have eq : (fun a => safe p η U (C a)) = D.indicator (fun a => U p (C a)) := by
    funext a
    simp only [safe,Set.indicator,D,mem_ofPred_eq]
  rw [eq]
  apply masked_measurable md
  apply (m.comp (measurable_subtype_coe (p := fun a => a ∈ D))).enumerate
  intro E n x mx inj e
  let y := fun a i => (x i a).1
  let w := fun a i => (x i a).2
  have dy : Measurable y := Measurable.of_eval fun i => (mx i).fst
  have dw : Measurable w := Measurable.of_eval fun i => (mx i).snd
  have mem (a : E) (i) : x i a ∈ C a.val.val := by rw [e a]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have d (a : E) : y a ∈ allowedSet η p n :=
    fun i j n => a.val.property.1 _ (mem a i) _ (mem a j) ((inj a).ne n)
  have q (a : E) : U p (C a.val.val) = sector p U (w a) (y a) Finset.univ := by
    have t (i) : rep p (y a i) = y a i := by
      cases p with
      | none => rfl
      | some q => exact q.wrap_of_mem (a.val.property.2 _ rfl _ (mem a i))
    rw [sector,e a,show (fun i => (rep p (y a i),w a i)) = fun i => x i a by
      funext i; rw [t]]
  change Measurable fun a : E => U p (C a.val.val)
  simp only [q]
  apply cases_countable (f := fun a σ => sector p U σ (y a) Finset.univ) dw
  intro σ
  have t : ContinuousOn (fun z => sector p U σ z Finset.univ) (allowedSet η p n) :=
    fun z hz => (h.2.2 p hp n z σ hz).continuousAt.continuousWithinAt
  exact (continuousOn_iff_continuous_domRestrict.mp t).measurable.comp (dy.subtype_mk (h := d))

lemma many_erase (h : Many C) {x : α → Plane × Bits} (m : Measurable x) :
    Many fun a => (C a).erase (x a) := by
  have e (a) : (C a).erase (x a) = (C a).filter fun y => y ≠ x a := by ext; simp [and_comm]
  simp only [e]
  exact h.filter fun _ _ _ mg _ my => (measurableSet_eq_fun my (m.comp mg)).compl

lemma pair_plane (a : Params) (m : Many C) : Measurable fun i =>
    ∑ x ∈ C i, ∑ y ∈ (C i).erase x, Gen.V a.w.m a.w.n ‖x.1-y.1‖ := by
  apply m.sum
  intro δ _ _ mg x mx
  apply (many_erase (m.comp mg) mx).sum
  intro δ' _ _ mt y my
  have t := ((mx.fst.comp mt).sub my.fst).norm
  unfold Gen.V
  fun_prop

lemma safe_plane (a : Params) {L : ℝ} (h : Regular a.η L U) (m : Many C) :
    Measurable fun i => planeH a (fun p => safe p a.η U) (C i) :=
  ((pair_plane a m).const_mul _).add (safe_meas (p := none) h (by simp) m)

end Orient.Evo.Dyn
