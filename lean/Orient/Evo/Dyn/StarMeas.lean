import Orient.Evo.Dyn.Kernel
import Orient.Evo.Low.Tensor

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {S : α → Set Plane} {X : α → Cloud}
  {x : α → Plane} {Y : α → Patch}

@[fun_prop] lemma step_meas : Measurable step01 :=
  (show Differentiable ℝ step01 from Low.diff_step).continuous.measurable

@[fun_prop] lemma rise_meas (a b : ℝ) : Measurable (rise a b) := by
  unfold rise; fun_prop

@[fun_prop] lemma fall_meas (a b : ℝ) : Measurable (fall a b) := by
  unfold fall; fun_prop

@[fun_prop] lemma cap_meas (a : ℝ) : Measurable (cap a) := fall_meas _ _

@[fun_prop] lemma err_meas (a : ℝ) : Measurable (err a) := by unfold err; fun_prop

@[fun_prop] lemma cross_meas {x y : α → Plane} (u : Measurable x) (v : Measurable y) :
    Measurable fun a => Local.cross (x a) (y a) := by
  unfold Local.cross
  fun_prop

lemma star_meas (s : Listed S) (u : Measurable x) {y : α → Fin 6 → Plane} (v : Measurable y)
    (l a b d : ℝ) : Measurable fun z => Concrete.star (S z) l a b d (x z) (y z) := by
  unfold Concrete.star
  refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ => ?_) ?_
  · have m := (measurable_pi_apply i).comp v
    have n := (measurable_pi_apply (i+1)).comp v
    exact (((fall_meas a b).comp ((err_meas l).comp (m.sub u))).mul
      ((fall_meas a b).comp ((err_meas l).comp (n.sub m)))).mul
      ((rise_meas _ _).comp ((cross_meas (m.sub u) (n.sub u)).div_const _))
  apply s.tprod (f := fun z w => if w = x z ∨ w ∈ range (y z) then 1
    else rise d 1.34 (‖w-x z‖/l))
  intro w mw
  exact Measurable.ite ((measurableSet_eq_fun mw u).union (ex_meas fun i =>
      measurableSet_eq_fun ((measurable_pi_apply i).comp v) mw)) measurable_const
    ((rise_meas _ _).comp ((mw.sub u).norm.div_const l))

lemma placements_listed (s : Listed S) (u : Measurable x) (n : ℕ) :
    Listed fun a => placements (S a) (x a) n := by
  refine tuple_listed s (ball (4*n+1)) (fun a Y h => ⟨fun _ hi => h.2.2.1 hi,h.2.2.2⟩) ?_
  intro y m
  have v (i) := (measurable_pi_apply i).comp m
  refine (measurableSet_eq_fun (v 0) u).inter ((injective_meas v _).inter ?_)
  have t : MeasurableSet {a | MapsTo (y a) (↑(ball (4*n+1))) (S a)} := by
    exact all_meas (P := fun i a => i ∈ ball (4*n+1) → y a i ∈ S a)
      fun i => (fixed_pred _).imp (s.item _ (v i))
  exact t.inter (all_meas fun i => (fixed_pred _).imp
    (measurableSet_eq_fun (v i) measurable_const))

lemma factor_meas (s : Listed S) (m : Measurable Y) (l τ : ℝ) (n : ℕ) :
    Measurable fun a => factor (S a) l τ n (Y a) :=
  Finset.measurable_fun_prod _ fun i _ => star_meas s ((measurable_pi_apply i).comp m)
    (Measurable.of_eval fun j => (measurable_pi_apply (i+eu j)).comp m) _ _ _ _

lemma gate_meas (s : Listed S) (u : Measurable x) (l τ : ℝ) (n : ℕ) :
    Measurable fun a => gateOn (S a) l τ (x a) n := by
  have t := (placements_listed s u n).tsum (f := fun a y => factor (S a) l τ n y)
    fun _ m => factor_meas s m l τ n
  exact measurable_const.min (measurable_const.max (t.div_const _))

lemma spoke_list (s : Listed S) (u : Measurable x) : Listed fun a =>
    {y : Fin 6 → Plane | Function.Injective y ∧ ∀ i, y i ∈ S a ∧ y i ≠ x a} := by
  constructor
  · intro y my
    have t (i : Fin 6) := (measurable_pi_apply i).comp my
    have w : MeasurableSet {a | Function.Injective (y a)} := by
      simpa only [injOn_univ] using injective_meas (y := y) t univ
    exact w.inter (all_meas fun i => (s.item _ (t i)).inter (measurableSet_eq_fun (t i) u).compl)
  obtain ⟨ι,c,z,m,e⟩ := s.cover
  refine ⟨Fin 6 → ι,inferInstance,fun f a i => z (f i) a,
    fun f => Measurable.of_eval fun i => m _,?_⟩
  intro a y hy
  have q (i) : ∃ j, z j a = y i := e a (hy.2 i).1
  choose f hf using q
  exact ⟨f,funext hf⟩

lemma trigger_meas (s : Listed S) {z : α → Plane × Bits} (m : Measurable z)
    (a : Params) (l : ℝ) (j : ℕ) :
    Measurable fun i => trigger a l j (S i) (z i) := by
  have b := (spoke_list s m.fst).tsum
    (f := fun i y => Concrete.star (S i) l (a.tol j) ((a.tol j+a.tol (j+1))/2) 1.31 (z i).1 y)
    fun _ my => star_meas s m.fst my l (a.tol j) ((a.tol j+a.tol (j+1))/2) 1.31
  have d : MeasurableSet {i | ∃ k ∈ (z i).2, k ≤ a.topBit j} :=
    m.snd (Set.to_countable {w : Bits | ∃ k ∈ w, k ≤ a.topBit j}).measurableSet
  exact Measurable.ite d measurable_const (measurable_const.sub (b.div_const _))

end Orient.Evo.Dyn
