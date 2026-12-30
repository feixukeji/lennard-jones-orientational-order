import Orient.Evo.Dyn.ColourMeas
import Orient.Evo.Dyn.Patches

/-! Measurability is propagated along the actual backward recursion.
All channel parameters vary with the outer variables. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

def refillDensity (r : Run) (j : ℕ) (p : Period) (ν : Channel) (D : Cloud) :=
  ENNReal.ofReal (r.refill j p ν D * r.gamma j p ν D * Real.exp (r.localH j p ν D))

structure KernelMeas (r : Run) (j : ℕ) (p : Period) : Prop where
  prelim : ∀ (δ : Type) [MeasurableSpace δ] {z : δ → Plane} {X : δ → Cloud},
    Measurable z → Many X → Measurable fun a => r.prelim j p (z a) (X a)
  polygon : ∀ (δ : Type) [MeasurableSpace δ] {z : δ → Plane} {C : δ → Cloud}
    {v : δ → Patch} {x : δ → Plane}, Measurable z → Many C → Measurable v → Measurable x →
      MeasurableSet {a | x a ∈ r.polygon j p (z a,C a,v a)}
  old : ∀ (δ : Type) [MeasurableSpace δ] {z : δ → Plane} {C : δ → Cloud}
    {v : δ → Patch} {A : δ → Cloud}, Measurable z → Many C → Measurable v → Many A →
      Measurable fun a => r.old j p (z a,C a,v a) (A a)
  refill : ∀ (δ : Type) [MeasurableSpace δ] {z : δ → Plane} {C : δ → Cloud}
    {v : δ → Patch} {D : δ → Cloud}, Measurable z → Many C → Measurable v → Many D →
      Measurable fun a => refillDensity r j p (z a,C a,v a) (D a)

variable {r : Run} {j : ℕ} {p : Period} {f : Config → Test}
  {α : Type} [MeasurableSpace α] {S : α → Config} {X C D : α → Cloud}
  {z : α → Plane} {n : α → ℕ} {v : α → Patch}

namespace KernelMeas
variable (h : KernelMeas r j p)
include h

lemma fill_meas (m : MeasTest f) (s : Measurable S) (c : Measurable n)
    (a : Measurable z) (b : Many C) (u : Measurable v) (d : Many D) :
    Measurable fun i => fill r p j (f (S i)) (z i,C i,v i) (n i) (D i) :=
  (h.refill _ a b u d).mul (m _ s (b.union d) (c.add d.card))

lemma integrate_meas (m : MeasTest f) (s : Measurable S) (c : Measurable n)
    (a : Measurable z) (b : Many C) (u : Measurable v) :
    Measurable fun i => integrate (r.a.topBit j+1) (r.polygon j p (z i,C i,v i))
      (fill r p j (f (S i)) (z i,C i,v i) (n i)) := by
  refine labelled_lintegral (B := fun i => r.polygon j p (z i,C i,v i))
    (h.polygon _ (a.comp measurable_fst) (b.comp measurable_fst)
      (u.comp measurable_fst) measurable_snd) _ _ ?_
  intro δ _ g mg Y my
  exact h.fill_meas m (s.comp mg) (c.comp mg) (a.comp mg) (b.comp mg) (u.comp mg) my

lemma zn_meas (a : Measurable z) (b : Many C) (u : Measurable v) :
    Measurable fun i => r.Zn j p (z i,C i,v i) := by
  refine labelled_lintegral (B := fun i => r.polygon j p (z i,C i,v i))
    (h.polygon _ (a.comp measurable_fst) (b.comp measurable_fst)
      (u.comp measurable_fst) measurable_snd) (r.a.topBit j+1)
    (fun i => refillDensity r j p (z i,C i,v i)) ?_
  intro δ _ g mg Y my
  exact h.refill _ (a.comp mg) (b.comp mg) (u.comp mg) my

lemma cutoff_meas (a : Measurable z) (b : Many C) (u : Measurable v) :
    Measurable fun i => r.cutoff j (r.Zn j p (z i,C i,v i)) := by
  have w := h.zn_meas a b u
  have t : Measurable stepFn := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const
  have q : Measurable step01 := t.div (t.add (t.comp (measurable_const.sub measurable_id)))
  unfold Run.cutoff
  refine Measurable.ite (measurableSet_eq_fun w measurable_const) measurable_const ?_
  exact (q.comp ((w.ennreal_toReal.log.add_const _).div_const _)).div w.ennreal_toReal

lemma at_meas (m : MeasTest f) (s : Measurable S) (c : Measurable n)
    (a : Measurable z) (b : Many X) :
    Measurable fun i => atCentre r p j (f (S i)) (X i) (n i) (z i) := by
  refine Measurable.add (Measurable.mul (Measurable.ennreal_ofReal
    (measurable_const.div (measurable_const.add (h.prelim _ a b)))) (m _ s b c)) ?_
  apply b.powersum
  intro δ _ g mg A ma
  have mc := (b.comp mg).diff ma
  apply (labels_listed r j mc).tsum (f := fun i y =>
    let ν := (z (g i), X (g i) \ A i,y)
    ENNReal.ofReal (r.old j p ν (A i) * r.cutoff j (r.Zn j p ν)) *
      integrate (r.a.topBit j+1) (r.polygon j p ν)
        (fill r p j (f (S (g i))) ν (n (g i)+(A i).card)))
  intro y my
  exact ((h.old _ (a.comp mg) mc my ma).mul
    (h.cutoff_meas (a.comp mg) mc my)).ennreal_ofReal.mul
      (h.integrate_meas m (s.comp mg) ((c.comp mg).add ma.card) (a.comp mg) mc my)

lemma attempt_meas (m : MeasTest f) : MeasTest fun S => attempt r p j (f S) := by
  intro δ _ S X c ms mx mc
  have e := h.at_meas m (ms.comp (measurable_fst (β := Plane))) (mc.comp measurable_fst)
    measurable_snd (mx.comp measurable_fst)
  exact Measurable.const_mul (Measurable.lintegral_prod_right' (ν := volume.restrict p.domain) e) _

lemma attempt_scalar (m : MeasTest f) (S : Config) : MeasAttempt r p j (f S) := by
  refine ⟨fun X n => (h.at_meas m (measurable_const (a := S)) (measurable_const (a := n))
    measurable_id (Many.const X)).aemeasurable,?_⟩
  rintro ⟨z,C,v⟩ c n
  apply Measurable.aemeasurable
  refine Finset.measurable_fun_sum _ fun w _ => ?_
  exact h.fill_meas m (measurable_const (a := S)) (measurable_const (a := c))
    (measurable_const (a := z)) (Many.const C) (measurable_const (a := v))
    (many_marks measurable_id w)

lemma iter_meas (m : MeasTest f) (n : ℕ) :
    MeasTest fun S => (attempt r p j)^[n] (f S) := by
  induction n with
  | zero => exact m
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact h.attempt_meas ih

lemma jump_meas (m : MeasTest f) : MeasTest fun S => jump r p j (f S) :=
  fun δ _ _ _ _ ms mx mc => Measurable.tsum fun n =>
    Measurable.const_mul (h.iter_meas m n δ ms mx mc) _

end KernelMeas

lemma back_meas (b : BitMeas r p) (ks : ∀ i < j, KernelMeas r i p)
    (m : MeasTest f) : MeasTest (fun S => back r p j (f S)) ∧ ∀ S, MeasBack r p j (f S) := by
  induction j generalizing f with
  | zero => exact ⟨m.install b 0,fun _ => trivial⟩
  | succ j ih =>
    have k := ks j (Nat.lt_succ_self _)
    have u := m.install b (j+1)
    have d := ih (fun i hi => ks i (Nat.lt_succ_of_lt hi)) (k.jump_meas u)
    simp only [back_succ,MeasBack]
    exact ⟨d.1,fun S => ⟨fun n => k.attempt_scalar (k.iter_meas u n) S,d.2 S⟩⟩

theorem events (b : BitMeas r p) (ks : ∀ i < j, KernelMeas r i p) : MeasEvents r j p := by
  intro B m
  have a := back_meas b ks (terminal_meas (r := r) (p := p) (j := j) m)
  exact ⟨(a.1.initial p).aemeasurable,a.2⟩

end Orient.Evo.Dyn
