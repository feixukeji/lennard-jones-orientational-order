import Orient.Statement
import LJExp.Weights
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-! The star test is Borel without choosing a measurable cyclic enumeration. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local
namespace Orient
open scoped ENNReal

variable {α : Type} [MeasurableSpace α] {c : α → Config}

lemma exists_point (hc : Measurable c) {p : α → Plane → Prop}
    (hp : MeasurableSet {z : α × Plane | p z.1 z.2}) :
    MeasurableSet {a | ∃ y ∈ (c a).val, p a y} := by
  let B := fun a => {y | p a y}
  have e : {a | ∃ y ∈ (c a).val, p a y} = {a | (c a).meas (B a) ≠ 0} := by
    ext a
    have hm : MeasurableSet (B a) := measurable_prodMk_left hp
    simp only [mem_ofPred, Config.meas_apply _ hm, Ne, Measure.count_eq_zero_iff,
      ← nonempty_iff_ne_empty]
    exact exists_congr fun _ => and_comm
  rw [e]
  exact (measurableSet_eq_fun (Config.measurable_meas_set hc (B := B) hp) measurable_const).compl

lemma exists_tuple (hc : Measurable c) {k : ℕ} {p : α → (Fin k → Plane) → Prop}
    (hp : MeasurableSet {z : α × (Fin k → Plane) | p z.1 z.2}) :
    MeasurableSet {a | ∃ v, (∀ i, v i ∈ (c a).val) ∧ p a v} := by
  induction k generalizing α with
  | zero =>
    have e : {a | ∃ v, (∀ i, v i ∈ (c a).val) ∧ p a v} =
        {a | p a (default : Fin 0 → Plane)} := by
      ext a
      simp only [mem_ofPred, Unique.exists_iff, Fin.forall_fin_zero, true_and]
      exact iff_of_eq (congrArg (p a) (Subsingleton.elim _ _))
    rw [e]
    exact (measurable_id.prodMk (measurable_const (a := (default : Fin 0 → Plane)))) hp
  | succ k ih =>
    let q := fun z : α × Plane => fun v : Fin k → Plane => p z.1 (Fin.cons z.2 v)
    have hq : MeasurableSet {z : (α × Plane) × (Fin k → Plane) | q z.1 z.2} := by
      suffices he : Measurable fun z : (α × Plane) × (Fin k → Plane) =>
          (Fin.cons z.1.2 z.2 : Fin (k+1) → Plane) from
        ((measurable_fst.comp measurable_fst).prodMk he) hp
      apply measurable_pi_iff.mpr
      intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact measurable_snd.comp measurable_fst
      | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd
    have h := exists_point (p := fun a y => ∃ v, (∀ i, v i ∈ (c a).val) ∧ q (a,y) v)
      hc (ih (hc.comp measurable_fst) hq)
    convert h using 1
    ext a
    simp only [mem_ofPred, q]
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨v 0, hv _, Fin.tail v, fun i => hv _, by simpa⟩
    · rintro ⟨y,hy,v,hv,h⟩
      exact ⟨Fin.cons y v, by simpa [Fin.forall_fin_succ] using And.intro hy hv, h⟩

lemma near_meas {x y : α → Plane} (hx : Measurable x) (hy : Measurable y) (ℓ) :
    MeasurableSet {a | near ℓ (x a) (y a)} :=
  (measurableSet_eq_fun hy hx).compl.inter (measurableSet_le (hy.sub hx).norm measurable_const)

lemma good_meas (hc : Measurable c) {x : α → Plane} (hx : Measurable x) (ℓ q : ℝ) :
    MeasurableSet {a | Good ℓ q (c a).val (x a)} := by
  let test := fun (a : α) (v : Fin 6 → Plane) =>
    Function.Injective v ∧ (∀ i, near ℓ (x a) (v i)) ∧
    (¬ ∃ y ∈ (c a).val, near ℓ (x a) y ∧ ∀ i, v i ≠ y) ∧
    ∀ i, err ℓ (v i - x a) ≤ q ∧ err ℓ (v (i+1) - v i) ≤ q ∧
      0 < Local.cross (v i - x a) (v (i+1) - x a)
  have e : {a | Good ℓ q (c a).val (x a)} =
      {a | ∃ y ∈ (c a).val, y = x a} ∩ {a | ∃ v, (∀ i, v i ∈ (c a).val) ∧ test a v} := by
    ext a
    simp only [Good, test, mem_inter_iff, mem_ofPred, forall_and, exists_eq_right,
      not_exists, not_and, not_forall, not_not, ne_eq]
    grind
  rw [e]
  refine (exists_point hc (measurableSet_eq_fun measurable_snd (hx.comp measurable_fst))).inter
    (exists_tuple hc ?_)
  let X : α × (Fin 6 → Plane) → Plane := x ∘ Prod.fst
  let v := fun (i : Fin 6) (z : α × (Fin 6 → Plane)) => z.2 i
  have mx : Measurable X := hx.comp measurable_fst
  have mv (i) : Measurable (v i) := (measurable_pi_apply _).comp measurable_snd
  simp only [test, Function.Injective, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    ((MeasurableSet.iInter fun i => near_meas mx (mv i) ℓ).inter
      (MeasurableSet.inter (MeasurableSet.compl ?_) (MeasurableSet.iInter fun i => ?_)))
  · by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun (mv i) (mv j)).compl
  · refine exists_point (hc.comp measurable_fst) ?_
    simp only [ofPred_and, ofPred_forall]
    exact (near_meas (mx.comp measurable_fst) measurable_snd ℓ).inter
      (MeasurableSet.iInter fun i =>
        (measurableSet_eq_fun ((mv i).comp measurable_fst) measurable_snd).compl)
  · have me : Measurable (err ℓ) := by unfold err; fun_prop
    have mc : Measurable (Function.uncurry Local.cross) := by
      unfold Function.uncurry Local.cross
      exact (((continuous_coord _).measurable.comp measurable_fst).mul
        ((continuous_coord _).measurable.comp measurable_snd)).sub
        (((continuous_coord _).measurable.comp measurable_fst).mul
        ((continuous_coord _).measurable.comp measurable_snd))
    exact (measurableSet_le (me.comp ((mv i).sub mx)) measurable_const).inter
      ((measurableSet_le (me.comp ((mv (i+1)).sub (mv i))) measurable_const).inter
        (measurableSet_lt measurable_const
          (mc.comp (((mv i).sub mx).prodMk ((mv (i+1)).sub mx)))))

lemma complex_sum (hc : Measurable c) {g : α → Plane → ℂ}
    (hg : Measurable (Function.uncurry g))
    (hs : ∀ a, Summable fun y : (c a).val => g a y.val) :
    Measurable fun a => ∑' y : (c a).val, g a y.val := by
  apply measurable_of_re_im
  · change Measurable fun a => Complex.reCLM (∑' y : (c a).val, g a y.val)
    simp_rw [fun a => Complex.reCLM.map_tsum (hs a)]
    exact Exp.measurable_tsum_conf hc (g := fun a y => (g a y).re) hg.re
  · change Measurable fun a => Complex.imCLM (∑' y : (c a).val, g a y.val)
    simp_rw [fun a => Complex.imCLM.map_tsum (hs a)]
    exact Exp.measurable_tsum_conf hc (g := fun a y => (g a y).im) hg.im

lemma finite_support (S : Config) {g : Plane → ℂ} {R : ℝ} (h : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) :
    Summable fun y : S.val => g y.val := by
  refine summable_of_hasFiniteSupport (((S.2 R).preimage
    Subtype.val_injective.injOn).subset fun y hy => ?_)
  exact ⟨y.property, mem_closedBall_zero_iff.mpr (h _ hy)⟩

lemma mark_meas (ℓ q : ℝ) :
    Measurable fun z : Config × Plane => mark ℓ q z.1.val z.2 := by
  classical
  unfold mark
  refine Measurable.ite (good_meas measurable_fst measurable_snd _ _)
    (Measurable.div_const (complex_sum measurable_fst
      (g := fun z y => if near ℓ z.2 y then bond (y-z.2) else 0) ?_ ?_) _) measurable_const
  · have mb : Measurable bond := by
      refine (Measurable.div ?_ measurable_norm.complex_ofReal).pow_const _
      exact measurable_of_re_im (continuous_coord 0).measurable (continuous_coord 1).measurable
    exact Measurable.ite (near_meas (measurable_snd.comp measurable_fst) measurable_snd _)
      (mb.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))) measurable_const
  · intro z
    refine finite_support z.1 (g := fun y => if near ℓ z.2 y then bond (y-z.2) else 0)
      (R := 13/10*ℓ + ‖z.2‖) ?_
    intro y hy
    split_ifs at hy with h
    · linarith [h.2, norm_le_norm_sub_add y z.2]
    · contradiction

lemma G_meas (ℓ q : ℝ) :
    Measurable (G ℓ q (Local.square 0 1)) := by
  refine complex_sum measurable_id (g := fun S =>
    (Local.square 0 1).indicator (mark ℓ q S.val))
    ((mark_meas ℓ q).indicator (measurable_snd (measurableSet_square 0 1))) fun S =>
    finite_support S (R := 2*1) fun y hy => ?_
  exact mem_closedBall_zero_iff.mp (square_subset_ball_zero _
    (by by_contra hh; exact hy (indicator_of_notMem hh _)))

end Orient
