import Order.SeamOutput
import Orient.Evo.Dyn.Selection
import Orient.Rec.Fibre.Probes

/-! Measurability of the physical representatives and of the sewing constraints. -/
noncomputable section
open LJ LJ.Local MeasureTheory
open scoped Classical
namespace Orient.Swap.Str.Trial
open Concrete Evo.Dyn

variable {α : Type} [MeasurableSpace α] {C A : α → Cloud} {X : α → Patch}

lemma physical_meas (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel)
    (m : Measurable X) : Measurable fun i => physical a j l p ν (X i) := by
  apply Measurable.of_eval
  intro v
  exact measurable_const.add ((measurable_const (a := (Real.sqrt a.β)⁻¹)).smul
    ((rotP (angle (a.R j) p ν)).continuous.measurable.comp ((measurable_pi_apply v).comp m)))

private lemma wrapped_sites (p : Period) (V : Finset Lattice) (m : Measurable X) :
    Many fun i => V.image fun v => (p.wrap (X i v),(∅ : Bits)) := by
  apply (Many.const V).map
  intro δ _ f mf y my
  exact ((Rec.Fibre.wrap p).comp (cases_countable (f := fun i v => X (f i) v) my
    fun v => (measurable_pi_apply v).comp (m.comp mf))).prodMk measurable_const

private lemma down_many (p : Period) (d : Many C) : Many fun i => End.down p (C i) :=
  d.map (p := fun _ x => (p.wrap x.1,x.2)) fun _ _ _ _ _ h =>
    ((Rec.Fibre.wrap p).comp h.fst).prodMk h.snd

lemma output_many (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o t : Bool)
    (d : Many C) (m : Measurable X) :
    Many fun i => (outputSeam r j p q ν o t (C i) (X i)).physical := by
  let b := if t then q else p
  let V := supplied (r.a.R j) o t
  have w := wrapped_sites b V (physical_meas r.a j (r.spacing j) p ν m)
  simp only [outputSeam,End.down,Run.move,End.sites,Finset.image_image,Function.comp_def,id_eq]
  exact w.union (down_many b d)

private lemma cloud_eq (d : Many C) (u : Many A) : MeasurableSet {i | C i = A i} := by
  simp only [le_antisymm_iff]
  exact (d.list.all fun y h => u.list.item y h).inter (u.list.all fun y h => d.list.item y h)

lemma sewing_meas (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (o t : Bool)
    (u : Many A) (d : Many C) (m : Measurable X) :
    MeasurableSet {i | sewing a j l p ν o t (A i) (X i) (C i)} := by
  let V := supplied (a.R j) o t
  let b := if t then torus a j l p ν else p
  have y := physical_meas a j l p ν m
  have points := (wrapped_sites b V y).union (down_many b d)
  have x (v) := (measurable_pi_apply v).comp m
  have zero : MeasurableSet {i | ∀ v ∉ V, X i v = 0} :=
    all_meas fun v => (fixed_pred _).imp (measurableSet_eq_fun (x v) measurable_const)
  have empty : MeasurableSet {i | o = false → C i = ∅} :=
    (fixed_pred _).imp (cloud_eq d (Many.const ∅))
  have inside' : MeasurableSet {i | ∀ w ∈ C i, inside (a.R j) (physical a j l p ν (X i)) w.1} :=
    d.list.all fun _ h => inside_meas y h.fst _
  have card : MeasurableSet {i | (A i).card = V.card + (C i).card} :=
    measurableSet_eq_fun u.card (measurable_const.add d.card)
  have small : MeasurableSet {i | ∀ v ∈ V, ‖X i v‖ ≤ size a j} :=
    forall_on V fun v _ => measurableSet_le (x v).norm measurable_const
  refine zero.inter (empty.inter (inside'.inter ((cloud_eq u points).inter
    (card.inter (small.inter ?_)))))
  exact forall_on V fun v _ => forall_on V fun w _ => all_meas fun _ =>
    (fixed_pred _).imp (measurableSet_le ((x v).sub (x w)).norm measurable_const)

end Orient.Swap.Str.Trial
