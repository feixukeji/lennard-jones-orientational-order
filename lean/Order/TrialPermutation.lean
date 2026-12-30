import Order.TrialBase

/-! The two changes of order put the unlabelled cores next to one another.
Their whole reference measures travel with them. -/
noncomputable section
open LJ MeasureTheory
open scoped Classical
namespace Orient.Swap.Str
open Concrete

private lemma regroup {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1,z.2.1),z.1.2,z.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have sw : MeasurePreserving (fun z : B × C × D => (z.2.1,z.1,z.2.2))
      (b.prod (c.prod d)) (c.prod (b.prod d)) :=
    (measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id d)).comp
        ((measurePreserving_prodAssoc b c d).symm _))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm _).comp
    (((MeasurePreserving.id a).prod sw).comp (measurePreserving_prodAssoc a b (c.prod d)))

private lemma with_cores {A B C D X : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace X]
    {a : Measure A} {b : Measure B} {c : Measure C} {d : Measure D}
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] {e : A × B → C × D}
    (h : MeasurePreserving e (a.prod b) (c.prod d)) (μ : Bool → Measure X)
    [∀ i, SFinite (μ i)] (both : Bool) :
    MeasurePreserving (fun z : (A × X) × (B × X) =>
      (((e (z.1.1,z.2.1)).1,if both then z.1.2 else z.2.2),
      (e (z.1.1,z.2.1)).2,if both then z.2.2 else z.1.2))
      ((a.prod (μ true)).prod (b.prod (μ false))) ((c.prod (μ both)).prod (d.prod (μ (!both)))) := by
  have sw : MeasurePreserving (fun z : X × X =>
      (if both then z.1 else z.2,if both then z.2 else z.1))
      ((μ true).prod (μ false)) ((μ both).prod (μ (!both))) := by
    cases both
    · exact Measure.measurePreserving_swap
    exact MeasurePreserving.id _
  exact (regroup c d (μ both) (μ (!both))).comp
    ((h.prod sw).comp (regroup a (μ true) b (μ false)))

variable {r : Run} {j n : ℕ} {p q : Period} {ν : Channel} {both o t : Bool}
    {F : Coordinates r.a j (n+1) both}

abbrev restMap (a : Params) (j n : ℕ) (b : Bool) :=
  (trialRest a j n b true b × trialRest a j n b false true) →
  trialRest a j n b b b × trialRest a j n b (!b) true

def rearranges (a : Params) (j n : ℕ) (b : Bool) (f : restMap a j n b) :=
  let R := a.R j
  let k := n+1
  ∀ x : seamSpace a j true b, ∀ y : seamSpace a j false true,
    let X := fieldRead a j true b x
    let Y := fieldRead a j false true y
    f ((otherRead R k b true b x.1,x.2),otherRead R k b false true y.1,y.2) =
      ((restrict (supplied R b b \ strips R k b) (exchange R k b X Y),
        if b then x.2 else y.2),
        restrict (supplied R (!b) true \ strips R k b) (exchange R k b Y X),
        if b then y.2 else x.2)

theorem trial_perm (r : Run) (j n : ℕ) (p : Period) (ν : Channel) (both : Bool)
    (hw : 0 < width (r.a.R j) (n+1)) :
    let V := trialVol r j n p ν both
    ∃ f : restMap r.a j n both, MeasurePreserving f
      ((V true both).prod (V false true)) ((V both both).prod (V (!both) true)) ∧
        rearranges r.a j n both f := by
  intro V
  obtain ⟨e,mp,read⟩ := other_swap hw both
  have fin (o t : Bool) :
      IsFiniteMeasure (otherVol (r.a.R j) (n+1) both o t (size r.a j)) :=
    ⟨by rw [otherVol,Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  refine ⟨_,with_cores (mp (size r.a j)) (coreVol r j p ν) both,?_⟩
  unfold rearranges
  intro R k x y X Y
  dsimp only
  rw [read x.1 y.1]
  rfl

namespace TrialSplit
variable (S : TrialSplit r j n p q ν both F)

lemma decode_coord (z : Vec F.white.dim × trialRest r.a j n both o t) :
    z.1 = F.white.project (S.decode o t z).field := by
  exact congrArg Prod.fst (((S.E o t).apply_symm_apply z).symm.trans (S.encode o t _))

lemma decode_encode (Z : Patch) (d : coreSpace r.a j)
    (off : ∀ v ∉ supplied (r.a.R j) o t, Z v = 0) :
    S.decode o t (F.white.project Z,
      restrict (supplied (r.a.R j) o t \ strips (r.a.R j) (n+1) both) Z,d) =
      outputSeam r j p q ν o t (Evo.Dyn.draw d) Z := by
  let V := supplied (r.a.R j) o t
  let x : seamSpace r.a j o t := (restrict V Z,d)
  have e : fieldRead r.a j o t x = Z := by
    funext v
    change (if h : v ∈ V then Z (⟨v,h⟩ : V).val else 0) = Z v
    split
    · rfl
    exact (off v (by assumption)).symm
  have en : S.E o t x = (F.white.project Z,
      restrict (V \ strips (r.a.R j) (n+1) both) Z,d) := by
    rw [S.encode,e]
    exact congrArg (fun Y => (F.white.project Z,
      restrict (V \ strips (r.a.R j) (n+1) both) Y,d)) e
  rw [decode,← en,MeasurableEquiv.symm_apply_apply]
  exact congrArg (outputSeam r j p q ν o t (Evo.Dyn.draw d)) e

end TrialSplit

abbrev jointSpace (a : Params) (j n : ℕ) (b : Bool) (d : ℕ) :=
  (Vec d × Vec d) × trialRest a j n b true b × trialRest a j n b false true

namespace TrialSplit
variable {a : Params} {U : Correction} {F : Coordinates a j (n+1) both}
  (S : TrialSplit (run a U) j n p q ν both F)

theorem decode_perm {f : restMap a j n both} (perm : rearranges a j n both f)
    (z : jointSpace a j n both F.white.dim) :
    let r := run a U
    let x := S.decode true both (z.1.1,z.2.1)
    let y := S.decode false true (z.1.2,z.2.2)
    let u := plusSeam r j n p q ν both x y
    let v := minusSeam r j n p q ν both x y
    Crossed r j p ν (n+1) both x y u v →
      S.decode both both (mix F.white.multiplier z.1,(f z.2).1) = u ∧
      S.decode (!both) true (mix (-F.white.multiplier) z.1,(f z.2).2) = v := by
  intro r x y u v cross
  let X := (S.E true both).symm (z.1.1,z.2.1)
  let Y := (S.E false true).symm (z.1.2,z.2.2)
  have first : z.1 = (F.white.project x.field,F.white.project y.field) :=
    Prod.ext (S.decode_coord (o := true) (t := both) (z.1.1,z.2.1))
      (S.decode_coord (o := false) (t := true) (z.1.2,z.2.2))
  have a₁ : z.2.1 = (otherRead (a.R j) (n+1) both true both X.1,X.2) :=
    congrArg Prod.snd (((S.E true both).apply_symm_apply (z.1.1,z.2.1)).symm.trans
      (S.encode true both X))
  have a₂ : z.2.2 = (otherRead (a.R j) (n+1) both false true Y.1,Y.2) :=
    congrArg Prod.snd (((S.E false true).apply_symm_apply (z.1.2,z.2.2)).symm.trans
      (S.encode false true Y))
  have second := (congrArg f (Prod.ext a₁ a₂)).trans (perm X Y)
  have cores (d e : coreSpace (run a U).a j) : Evo.Dyn.draw (if both then d else e) =
      if both then Evo.Dyn.draw d else Evo.Dyn.draw e := by split <;> rfl
  rw [first,second,(F.outputs _ _).1,(F.outputs _ _).2]
  constructor
  · refine (S.decode_encode (exchange (a.R j) (n+1) both x.field y.field)
      (if both then X.2 else Y.2) cross.ha.1.1).trans ?_
    exact congrArg (fun d => outputSeam r j p q ν both both d u.field) (cores X.2 Y.2)
  refine (S.decode_encode (exchange (a.R j) (n+1) both y.field x.field)
    (if both then Y.2 else X.2) cross.hb.1.1).trans ?_
  exact congrArg (fun d => outputSeam r j p q ν (!both) true d v.field) (cores Y.2 X.2)

end TrialSplit
end Orient.Swap.Str
