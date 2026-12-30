import Orient.Rec.Fibre.ContrastEvents
import Orient.Rec.Fibre.Unmarked

noncomputable section
open LJ LJ.Local LJ.Exp Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω α ι : Type} [MeasurableSpace Ω]

def TagM (f : Ω → Plane × α) :=
  (Measurable fun u => (f u).1) ∧ Disc fun u => (f u).2

def EntryM (f : Ω → α × Plane) :=
  (Disc fun u => (f u).1) ∧ Measurable fun u => (f u).2

lemma tagEq [Countable α] : Family.Compares (TagM (α := α) (Ω := Ω)) := by
  intro f g a b
  exact ((eqM _ _ a.1 b.1).and (a.2.eq b.2)).cong fun _ => Prod.ext_iff.symm

lemma tagGlue : Glue (TagM (α := α) (Ω := Ω)) := by
  intro ι _ p f g m n c e
  exact ⟨meas_glue p (fun i x => (f i x).1) _ m (fun i => (n i).1) c fun i x h => by rw [e i x h],
    disc_glue p (fun i x => (f i x).2) _ m (fun i => (n i).2) c fun i x h => by rw [e i x h]⟩

structure Sector (r : Run) (j : ℕ) (p : Period) (X : Ω → Cloud) (ι : Type) where
  ready : Ready r j
  fam : Family TagM X
  sites : Probes (fun u => support p (X u)) ι

namespace Sector
variable {r : Run} {j : ℕ} {p : Period} {X : Ω → Cloud} {x : Ω → Plane}
  [Countable ι] (h : Sector r j p X ι)

include h

omit [Countable ι] in
lemma pos {i} (hi : i ≤ j) : 0 < r.spacing i :=
  ell_pos (hn _) r.a.w.hm (zero_lt_one.trans
    (h.ready.valid.2.2.2.1.trans_le (h.ready.spaced.1 i hi).1.1))

omit [Countable ι] in
lemma birth_pos {k} (hk : k ≤ r.a.topBit j) : 0 < r.spacing (birth r.a k) := by
  apply h.pos
  unfold birth
  rw [dite_eq_left (show ∃ j, k ≤ r.a.topBit j from ⟨j,hk⟩)]
  exact Nat.find_min' _ hk

omit [Countable ι] in
lemma scale_pos (k) : 0 < spacingAt r j k := by
  unfold spacingAt
  split
  next t => exact h.birth_pos t
  exact h.pos le_rfl

lemma chart (m : Measurable x) {l} (hl : 0 < l) (s : ℕ) :
    PatchM (fun u => Concrete.chart (support p (X u)) l r.a.τ (x u) s) :=
  Probes.chartM (C := fun u => p.lift (points (X u))) h.sites m hl h.ready.valid.2.2.2.2.2.2.1
    h.ready.int.2.2.1 s

lemma gate (m : Measurable x) {k} (hk : k ≤ r.a.topBit j) :
    Measurable fun u => r.gate p (X u) (x u) k := by
  rw [h.ready.eqG]
  exact Probes.gateM (C := fun u => p.lift (points (X u))) h.sites m (h.birth_pos hk)
    h.ready.valid.2.2.2.2.2.2.1 h.ready.int.2.2.1 _

omit h [Countable ι] in
lemma wall : Measurable wallWeight := by
  have a : Measurable Orient.wall := by
    unfold Orient.wall
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const)
    fun_prop
  exact Measurable.ite (measurableSet_eq_fun a measurable_const) measurable_const
    a.ennreal_toReal.neg.exp

lemma survival (m : Measurable x) {k} (hk : k ≤ r.a.topBit j) :
    Measurable fun u => r.survival p (X u) (x u) k := by
  let Y := fun u => Concrete.chart (support p (X u)) (r.spacing (birth r.a k)) r.a.τ (x u) (2^k)
  have a := h.chart m (h.birth_pos hk) (2^k)
  simp only [Run.survival,Run.args,h.ready.eqC,contrasts,lengths,zero_add,List.map_map,Function.comp_def]
  suffices ∀ t : List (Patch → Plane × Plane), (∀ f ∈ t, f ∈ tests (2^k)) → Measurable
      (fun u => (t.map (fun f => wallWeight (Real.sqrt (2^k)*frob (f (Y u))/r.a.b))).prod) from
    this _ (fun _ hf => hf)
  intro t
  induction t with
  | nil => intro; exact measurable_const
  | cons f t ih =>
    intro g
    simp only [List.map_cons,List.prod_cons]
    exact (wall.comp ((measurable_const.mul (frobM (testM a (g _ (.head _))))).div_const _)).mul
      (ih (fun _ e => g _ (.tail _ e)))

lemma bits : Measurable (fun u => r.bits j p (X u) (X u)) := by
  unfold Run.bits
  apply h.fam.prod tagEq
  intro a ma
  apply Finset.measurable_prod
  intro k hk
  have t := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have f := (h.gate ma.1 t).mul ((measurable_const (a := (1:ℝ))).sub (h.survival ma.1 t))
  exact Measurable.ite (ma.2.test fun t => k ∈ t) f (measurable_const.sub f)

omit [Countable ι] in
lemma hard : Measurable (fun u => hardFactor r.a.η p (X u)) := by
  apply Measurable.sqrt
  apply h.fam.prod tagEq
  intro a ma
  have e : Family TagM (fun u => (X u).erase (a u)) := by
    convert h.fam.filter (P := fun u y => y ≠ a u) (fun f mf => (tagEq f a mf ma).neg) using 1
    funext u; ext y; simp [and_comm]
  exact e.prod tagEq fun _ mb => stepM.comp
    (((sepM p ma.1 mb.1).sub_const _).div_const _)

lemma good (m : Measurable x) : Event fun u => Good (r.spacing j) (r.a.tol j) (support p (X u)) (x u) :=
  h.sites.good m _ _

lemma adm : Event fun u => r.admissible j p (X u) := by
  have a : Event fun u => 0 < r.W j p (X u) := by
    apply (show Event fun u => 0 < hardFactor r.a.η p (X u) * r.bits j p (X u) (X u)
      from measurableSet_lt measurable_const (h.hard.mul h.bits)).cong
    intro u
    rw [Run.W,mul_assoc,mul_pos_iff_of_pos_left (Real.exp_pos _)]
  refine (Event.const _).and (Event.and ?_ (a.and (Event.and ?_ ?_)))
  · exact h.fam.ex fun _ m => (m.2.test (· ≠ ∅)).or (h.good m.1).neg
  · exact h.fam.all fun _ m => Event.and (m.1 (domain p))
      (m.2.test fun t => ∀ k ∈ t, k ≤ r.a.topBit j)
  exact h.fam.all fun f m => h.fam.all fun g n =>
    (tagEq f g m n).neg.imp (measurableSet_lt measurable_const (sepM p m.1 n.1))

end Sector
end Orient.Rec.Fibre
