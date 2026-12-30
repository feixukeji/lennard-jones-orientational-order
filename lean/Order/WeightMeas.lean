import Order.RecordCoordinates
import Orient.Evo.Dyn.Factors

/-! Integrate only on admissible configurations. Outside the separated
central sector the smooth part can be extended by zero. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code Fibre Evo.Dyn

def centralSmooth (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  if separated p r.a.η X ∧ inCell p X then r.smooth j p X else 0

variable {r : Run} {a : Params} {U : Correction} {j : ℕ} {p : Period}
  {α : Type} [MeasurableSpace α] {X : α → Cloud}

lemma smooth_meas (he : 0 < r.a.η) (inp : r.Input j) (hp : r.a.minL j ≤ p.L)
    (m : Many X) : Measurable fun x => centralSmooth r j p (X x) := by
  have energy := masked_energy r.a.w p r.a.η he m
  have corr := safe_meas (p := some p) (inp.1 j le_rfl).1
    (by rintro q e; cases e; exact hp) m
  convert (energy.const_mul (-r.a.β)).add corr using 1
  funext x
  simp only [centralSmooth,Run.smooth,safe,Pi.add_apply]
  split <;> simp

lemma admissible_weight {ι : Type} [Countable ι] (s : Sector (run a U) j p X ι)
    (inp : (run a U).Input j) (hp : a.minL j ≤ p.L) (m : Many X)
    {P : α → Prop} [DecidablePred P] (meas : Event P)
    (h : ∀ x, P x → (run a U).admissible j p (X x)) :
    Measurable fun x => if P x then ENNReal.ofReal ((run a U).W j p (X x)) else 0 := by
  have sm := smooth_meas s.ready.valid.2.2.1 inp hp m
  have t := ((((chem_meas a U j p m).add sm).exp.mul s.hard).mul s.bits).ennreal_ofReal
  let r := run a U
  have t' : Measurable fun x => if P x then ENNReal.ofReal
      (exp (r.chem j p (X x) + centralSmooth r j p (X x)) *
       hardFactor r.a.η p (X x) * r.bits j p (X x) (X x)) else 0 :=
    Measurable.ite meas t measurable_const
  convert t' using 1
  funext x
  by_cases ok : P x
  · have adm := h x ok
    have cell : inCell p (X x) := by
      rintro q e
      cases e
      exact fun i hi => (adm.2.2.2.1 i hi).1
    simp only [r,ok,↓reduceIte,Run.W,centralSmooth,adm.2.2.2.2,cell,and_self]
  simp [ok]

lemma cloud_many {n : ℕ} (σ : Fin n → Bits) {f : α → Fin n → Plane}
    (m : ∀ i, Measurable fun x => f x i) : Many fun x => cloud σ (f x) :=
  Many.image (x := fun i x => (f x i,σ i)) fun i => (m i).prodMk measurable_const

lemma chart_event {n : ℕ} (R : Ready r j)
    (pr : ∀ Y, r.admissible j p Y → Predictions r j p Y)
    (ok : ∀ Y, r.admissible j p Y → AtlasOK r j p Y)
    (σ : Fin n → Bits) {f : α → Fin n → Plane} (m : ∀ i, Measurable fun x => f x i)
    {P : α → Prop}
    (g : let A := {x : α // r.admissible j p (cloud σ (f x))}
         Labelled r j p (fun x : A => cloud σ (f x.val)) (Fin n × Lattice) →
           Event fun x : A => P x.val) :
    Event fun x => r.admissible j p (cloud σ (f x)) ∧ P x := by
  apply restrict_event (Fibre.sector R p σ m).adm
  let A := {x : α // r.admissible j p (cloud σ (f x))}
  exact g ⟨Fibre.sector R p σ (f := fun x : A => f x.val) (fun i => (m i).comp measurable_subtype_coe),
    fun x => x.property,fun x => pr _ x.property,fun x => ok _ x.property⟩

end Orient.Rec
