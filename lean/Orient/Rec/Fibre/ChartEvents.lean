import Orient.Rec.Fibre.StarEvents

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {C : Ω → Config} {x : Ω → Plane}
  {l τ : ℝ} {s : ℕ}

namespace Probes
variable (h : Probes (fun u => (C u).val) ι)

include h

lemma placedM (s : ℕ) (mx : Measurable x) {Y : Ω → Patch} (m : PatchM Y) :
    Event fun u => Y u ∈ placements (C u).val (x u) s := by
  have a : Event fun u => InjOn (Y u) ↑(ball (4*s+1)) :=
    Event.all fun i => (Event.const _).imp (Event.all fun j => (Event.const _).imp
      ((eqM _ _ (m i) (m j)).imp (Event.const _)))
  have b : Event fun u => MapsTo (Y u) ↑(ball (4*s+1)) (C u).val :=
    Event.all fun i => (Event.const _).imp (h.mem (m i))
  exact (eqM _ _ (m 0) mx).and (a.and (b.and (Event.all fun i =>
    (Event.const _).imp (eqM _ _ (m i) measurable_const))))

def patch (s : ℕ) (a : ball (4*s+1) → ι) (u : Ω) : Patch :=
  fun v => if hv : v ∈ ball (4*s+1) then h.val (a ⟨v,hv⟩) u else 0

omit [Countable ι] in
lemma patchM (s : ℕ) (a : ball (4*s+1) → ι) : PatchM (h.patch s a) := by
  intro i
  unfold patch
  by_cases e : i ∈ ball (4*s+1)
  · simp only [dite_eq_left e]; exact h.m _
  simp only [dite_eq_right e]; exact measurable_const

omit [Countable ι] in
lemma represents {u} {X} (m : X ∈ placements (C u).val (x u) s) :
    ∃ a, h.patch s a u = X := by
  choose a _ e using fun i : ball (4*s+1) => (h.spec u _).mp (m.2.2.1 i.property)
  refine ⟨a,funext fun i => ?_⟩
  unfold patch
  split
  next t => exact e ⟨i,t⟩
  next t => exact (m.2.2.2 i t).symm

def Best (C : Config) (x : Plane) (l τ : ℝ) (s : ℕ) (X : Patch) :=
  X ∈ placements C.val x s ∧ 0 < factor C.val l τ s X ∧
    ∀ Y ∈ placements C.val x s, 0 < factor C.val l τ s Y → key (X (1,0)) ≤ key (Y (1,0))

lemma best (mx : Measurable x) (hl : 0 < l) (τ : ℝ) (s : ℕ) {X} (m : PatchM (Ω := Ω) X) :
    Event fun u => Best (C u) (x u) l τ s (X u) := by
  have a : Event fun u => 0 < factor (C u).val l τ s (X u) :=
    measurableSet_lt measurable_const (factorM h hl τ s m)
  refine (h.placedM s mx m).and (a.and ?_)
  let P := fun u Y => Y ∈ placements (C u).val (x u) s → 0 < factor (C u).val l τ s Y →
    key (X u (1,0)) ≤ key (Y (1,0))
  have t : Event fun u => ∀ a, P u (h.patch s a u) := by
    apply Event.all
    intro a
    refine (h.placedM s mx (h.patchM s a)).imp (Event.imp
      (measurableSet_lt measurable_const (factorM h hl τ s (h.patchM s a))) ?_)
    exact (key_lt (h.patchM s a _) (m _)).neg.cong fun _ => not_lt
  exact t.cong fun u => ⟨fun e Y my => by
    obtain ⟨a,eq⟩ := h.represents (x := x) my
    exact (eq ▸ e a : P u Y) my,fun e a => e _⟩

lemma chartM (mx : Measurable x) (hl : 0 < l) (ht : 0 < τ) (hs : τ ≤ 1/1000) (s : ℕ) :
    PatchM (fun u => chart (C u).val l τ (x u) s) := by
  let A := (ball (4*s+1) → ι)
  let p (a : A) (u) := Best (C u) (x u) l τ s (h.patch s a u)
  have mp (a) : Event (p a) := h.best mx hl τ s (h.patchM s a)
  let q (a : Option A) := match a with
    | some i => p i
    | none => fun u => ¬ ∃ i, p i u
  let f (a : Option A) : Ω → Patch := match a with
    | some i => h.patch s i
    | none => fun _ => 0
  have mq : ∀ a, Event (q a)
    | some i => mp i
    | none => (Event.ex mp).neg
  have mf : ∀ a, PatchM (f a)
    | some i => h.patchM s i
    | none => fun _ => measurable_const
  intro v
  refine meas_glue q (fun a u => f a u v) _ mq (fun a => mf a _) ?_ ?_
  · intro u
    by_cases d : ∃ i, p i u
    · exact ⟨some d.choose,d.choose_spec⟩
    exact ⟨none,d⟩
  intro a u ha
  have e : chart (C u).val l τ (x u) s =
      if t : ∃ Y, Best (C u) (x u) l τ s Y then t.choose else 0 := rfl
  dsimp only
  rw [e]
  cases a with
  | none =>
    refine congrFun (dite_eq_right ?_) _
    rintro ⟨Y,my⟩
    obtain ⟨i,eq⟩ := h.represents (x := x) (u := u) my.1
    exact ha ⟨i,by change Best _ _ _ _ _ _; rw [eq]; exact my⟩
  | some i =>
    change Best (C u) (x u) l τ s (h.patch s i u) at ha
    have d : ∃ Y, Best (C u) (x u) l τ s Y := ⟨_,ha⟩
    rw [dite_eq_left d]
    have b := d.choose_spec
    exact congrFun (unique_placement hl ht hs b.1 b.2.1.ne' ha.1 ha.2.1.ne'
      (key_injective (le_antisymm (b.2.2 _ ha.1 ha.2.1) (ha.2.2 _ b.1 b.2.1)))) v

end Probes

lemma gate_formula {S : Set Plane} {x : Plane} (hl : 0 < l) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    {X : Patch} (m : X ∈ placements S x s) (h : 0 < factor S l τ s X) :
    gateOn S l τ x s = min 1 (max 0 ((∑ i : Fin 6, factor S l τ s (X ∘ turn i false))/6)) := by
  let f : Fin 6 → placements S x s := fun a => ⟨_,rotate_mem m a⟩
  have e (i) : (f i).val (1,0) = X (eu i) := by
    change X (turn i false (eu 0)) = _
    rw [turn_eu,add_zero]
  have mem (i) : eu i ∈ ball (4*s+1) := by simpa only [zero_add] using step_mem (zero_mem (4*s)) i
  have inj : Function.Injective f := by
    intro i k eq
    exact eu_inj (m.2.1 (mem i) (mem k) (by rw [← e,← e,eq]))
  have off (Z : placements S x s) (hz : Z ∉ Finset.univ.image f) : factor S l τ s Z.val = 0 := by
    by_contra ne
    have a := frame_of_factor hl ht hs Z.property ne
    have b := frame_of_factor hl ht hs m h.ne'
    obtain ⟨i,hi⟩ := first_spoke hl a b (Z.property.1.trans m.1.symm)
    have c := (f i).property
    apply hz
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext (funext fun v => ?_)⟩
    by_cases hv : v ∈ ball (4*s+1)
    · exact (b.rotate i).agree a hl (c.1.trans Z.property.1.symm) ((e i).trans hi) _ hv
    exact (c.2.2.2 _ hv).trans (Z.property.2.2.2 _ hv).symm
  rw [gateOn,tsum_eq_sum off,Finset.sum_image inj.injOn]

lemma Probes.gateM (h : Probes (fun u => (C u).val) ι) (mx : Measurable x)
    (hl : 0 < l) (ht : 0 < τ) (hs : τ ≤ 1/1000) (s : ℕ) :
    Measurable fun u => gateOn (C u).val l τ (x u) s := by
  let X := fun u => chart (C u).val l τ (x u) s
  have m : PatchM X := h.chartM mx hl ht hs s
  have a : Event fun u => 0 < factor (C u).val l τ s (X u) :=
    measurableSet_lt measurable_const (factorM h hl τ s m)
  let F := fun u => min 1 (max 0 ((∑ i : Fin 6, factor (C u).val l τ s (X u ∘ turn i false))/6))
  have t : Measurable F := measurable_const.min (measurable_const.max
    ((Finset.measurable_sum _ (fun i _ => factorM h hl τ s
      (X := fun u => X u ∘ turn i false) (fun _ => m _))).div_const _))
  refine meas_glue.split ((h.placedM s mx m).and a) t (measurable_const (a := 0))
    (fun _ z => gate_formula hl ht hs z.1 z.2) ?_
  intro u b
  exact le_antisymm (le_of_not_gt fun g => b (chart_of_gate hl ht hs g))
    (le_min zero_le_one (le_max_left _ _))

end Orient.Rec.Fibre
