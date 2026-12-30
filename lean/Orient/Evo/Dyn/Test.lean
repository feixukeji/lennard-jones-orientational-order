import Orient.Evo.Dyn.Folds
import Orient.Evo.Dyn.Colours

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {r : Run} {p : Period} {j : ℕ}

def MeasTest (f : Config → Test) :=
  ∀ (δ : Type) [MeasurableSpace δ] {S : δ → Config} {X : δ → Cloud} {c : δ → ℕ},
    Measurable S → Many X → Measurable c → Measurable fun a => f (S a) (X a) (c a)

lemma bad_meas {X : α → Cloud} (m : Many X) (p : Period) (r : Run) (j : ℕ) :
    Measurable fun a => decide (r.bad j p (X a)) := by
  have d : MeasurableSet {a | r.bad j p (X a)} := by
    apply m.list.some
    intro z hz
    exact (measurableSet_eq_fun hz.snd measurable_const).compl.union
      (good_meas (p.lift_measurable.comp (points_meas m)) hz.fst _ _).compl
  have e : (fun a => decide (r.bad j p (X a))) =
      fun a => if r.bad j p (X a) then true else false := by
    funext a
    split <;> simp_all
  rw [e]
  exact Measurable.ite d measurable_const measurable_const

lemma terminal_meas {B : Set Output} (m : MeasurableSet B) :
    MeasTest (terminal r j p B) := by
  intro δ _ S X c ms mx mc
  exact (measurable_const.indicator m).comp ((p.lift_measurable.comp ms).prodMk
    ((p.lift_measurable.comp (points_meas mx)).prodMk (mc.prodMk (bad_meas mx p r j))))

lemma bare_many {n : ℕ} {x : α → Fin n → Plane} (h : Measurable x) :
    Many fun a => bare (x a) :=
  Many.image (x := fun i a => (x a i,(∅:Bits))) fun i =>
    ((measurable_pi_apply i).comp h).prodMk measurable_const

lemma charge_measurable (p : Period) : Measurable (initialCost p) := by
  let B := fun z : Config × Config => p.domain \ z.2.val
  have m : Measurable fun z : Config × Config => z.1.meas (B z) :=
    Config.measurable_meas_set measurable_fst (B := B) ((measurable_snd p.domain_measurable).diff
      (((measurable_snd.comp measurable_fst).prodMk measurable_snd) LJ.Exp.measurableSet_mem))
  have d (z : Config × Config) : ⌊(z.1.meas (B z)).toReal⌋₊ = initialCost p z := by
    have t : MeasurableSet (B z) := p.domain_measurable.diff z.2.measurableSet_carrier
    have e : B z ∩ z.1.val = p.central z.1 \ p.central z.2 := by
      ext; simp only [B,Period.central,mem_inter_iff,Set.mem_sdiff]; tauto
    have fin : (p.central z.1 \ p.central z.2).Finite := (p.central_finite _).sdiff
    rw [Config.meas_apply _ t,e,Measure.count_apply_finite _ fin,ENNReal.toReal_natCast,
      Nat.floor_natCast,initialCost,ncard_eq_toFinset_card _ fin]
  rw [← funext d]
  exact m.ennreal_toReal.nat_floor

lemma MeasTest.initial {f : Config → Test} (h : MeasTest f) (p : Period) :
    Measurable fun z : Config × Config => f z.1 (plain z.2 p) (initialCost p z) :=
  measurable_plain measurable_snd (fun z X => f z.1 X (initialCost p z)) fun _ =>
    h _ (measurable_fst.comp measurable_fst) (bare_many measurable_snd)
      ((charge_measurable p).comp measurable_fst)

end Orient.Evo.Dyn
