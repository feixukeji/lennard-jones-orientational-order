import Orient.Rec.Fibre.Probes

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {S : Ω → Set Plane} {x y : Ω → Plane}

lemma stepM : Measurable step01 := by
  have a : Measurable stepFn := by
    unfold stepFn
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((measurable_const.div measurable_id).exp) measurable_const
  exact a.div (a.add (a.comp (measurable_const.sub measurable_id)))

lemma crossM (a : Measurable x) (b : Measurable y) :
    Measurable fun u => Local.cross (x u) (y u) :=
  ((coord a 0).mul (coord b 1)).sub ((coord a 1).mul (coord b 0))

lemma errM (l : ℝ) (m : Measurable x) : Measurable fun u => err l (x u) := by
  unfold err
  fun_prop

namespace Probes
variable (h : Probes S ι)

def restrict {P : Ω → Plane → Prop} (m : ∀ f, Measurable f → Event fun u => P u (f u)) :
    Probes (fun u => {z ∈ S u | P u z}) ι where
  val := h.val
  m := h.m
  onSite i u := h.onSite i u ∧ P u (h.val i u)
  active i := (h.active i).and (m _ (h.m i))
  spec u z := by simp only [mem_ofPred_eq,h.spec]; grind

include h

lemma tuple {κ : Type} [Finite κ] {P : Ω → (κ → Plane) → Prop}
    (m : ∀ f : Ω → κ → Plane, (∀ i, Measurable fun u => f u i) → Event fun u => P u (f u)) :
    Event fun u => ∃ f, (∀ i, f i ∈ S u) ∧ P u f := by
  let Y := fun (a : κ → ι) u i => h.val (a i) u
  apply (Event.ex (p := fun u a => (∀ i, h.onSite (a i) u) ∧ P u (Y a u)) fun a =>
    (Event.all fun i => h.active (a i)).and (m (Y a) fun i => h.m _)).cong
  intro u
  constructor
  · rintro ⟨a,ha,t⟩
    exact ⟨_,fun i => (h.spec _ _).mpr ⟨a i,ha i,rfl⟩,t⟩
  rintro ⟨f,hf,t⟩
  choose a ha e using fun i => (h.spec _ _).mp (hf i)
  exact ⟨a,ha,by rw [show Y a u = f from funext e]; exact t⟩

lemma good (m : Measurable x) (l q : ℝ) : Event fun u => Good l q (S u) (x u) := by
  refine (h.mem m).and ?_
  let P (u) (f : Fin 6 → Plane) := Function.Injective f ∧ (∀ i, near l (x u) (f i)) ∧
    (∀ y ∈ S u, near l (x u) y → ∃ i, f i = y) ∧
    ∀ i, err l (f i-x u) ≤ q ∧ err l (f (i+1)-f i) ≤ q ∧ 0 < Local.cross (f i-x u) (f (i+1)-x u)
  suffices a : Event fun u => ∃ f, (∀ i, f i ∈ S u) ∧ P u f by
    exact a.cong fun u => by simp only [P,forall_and]; grind
  apply h.tuple
  intro f mf
  refine Event.and (Event.all fun i => Event.all fun j => (eqM _ _ (mf i) (mf j)).imp (Event.const _))
    ((Event.all fun i => near_meas m (mf i) l).and ((h.all ?_).and (Event.all fun i => ?_)))
  · intro g mg
    exact Event.imp (near_meas m mg l) (Event.ex fun i => eqM _ _ (mf i) mg)
  exact Event.and (measurableSet_le (errM l ((mf i).sub m)) measurable_const)
    (Event.and (measurableSet_le (errM l ((mf (i+1)).sub (mf i))) measurable_const)
      (measurableSet_lt measurable_const (crossM ((mf i).sub m) ((mf (i+1)).sub m))))

end Probes

lemma tprod_cut {S : Set Plane} {P : Plane → Prop} (fin : {z ∈ S | P z}.Finite)
    (f : Plane → ℝ) (e : ∀ z, ¬P z → f z = 1) :
    (∏' z : S, f z.val) = ∏ z ∈ fin.toFinset, f z := by
  let A := {z : S | P z.val}
  have a : A.Finite := (fin.preimage Subtype.val_injective.injOn).subset fun z h => ⟨z.property,h⟩
  rw [tprod_eq_prod (s := a.toFinset) (by
    intro z hz
    exact e _ fun t => hz (a.mem_toFinset.mpr t))]
  exact Finset.prod_bij (fun z _ => z.val)
    (fun z hz => fin.mem_toFinset.mpr ⟨z.property,a.mem_toFinset.mp hz⟩)
    (fun _ _ _ _ h => Subtype.ext h) (fun z hz => by
      obtain ⟨m,t⟩ := fin.mem_toFinset.mp hz
      exact ⟨⟨z,m⟩,a.mem_toFinset.mpr t,rfl⟩) (fun _ _ => rfl)

variable {C : Ω → Config} (h : Probes (fun u => (C u).val) ι)

include h in
lemma otherM {l : ℝ} (hl : 0 < l) (m : Measurable x)
    {y : Ω → Fin 6 → Plane} (n : ∀ i, Measurable fun u => y u i) :
    Measurable fun u => ∏' z : (C u).val, if z.val = x u ∨ z.val ∈ range (y u)
      then (1:ℝ) else rise 1.3 1.34 (‖z.val-x u‖/l) := by
  let P := fun u (z : Plane) => ‖z-x u‖ ≤ 1.34*l
  let F := fun u z => if z = x u ∨ z ∈ range (y u) then (1:ℝ) else rise 1.3 1.34 (‖z-x u‖/l)
  have fin (u) : {z ∈ (C u).val | P u z}.Finite := by
    apply ((C u).2 (1.34*l+‖x u‖)).subset
    intro z hz
    have e := norm_add_le (z-x u) (x u)
    rw [sub_add_cancel] at e
    exact ⟨hz.1,mem_closedBall_zero_iff.mpr (e.trans (add_le_add hz.2 le_rfl))⟩
  have a := (h.restrict (P := P) (fun _ t => measurableSet_le (t.sub m).norm measurable_const)).finite fin
  have eq (u) : (∏' z : (C u).val, F u z.val) = ∏ z ∈ (fin u).toFinset, F u z := by
    apply tprod_cut (P := P u)
    intro z hz
    unfold F
    split
    · rfl
    exact rise_one (by norm_num) ((le_div_iff₀ hl).mpr (le_of_not_ge hz))
  change Measurable fun u => ∏' z : (C u).val, F u z.val
  simp_rw [eq]
  apply a.prod eqM
  intro f mf
  have e : Event fun u => f u ∈ range (y u) := Event.ex fun i => eqM _ _ (n i) mf
  exact Measurable.ite ((eqM _ _ mf m).or e) measurable_const
    (stepM.comp ((((mf.sub m).norm.div_const l).sub_const _).div_const _))

abbrev PatchM (X : Ω → Patch) := ∀ i, Measurable fun u => X u i

include h in
lemma factorM {l : ℝ} (hl : 0 < l) (τ : ℝ) (s : ℕ) {X : Ω → Patch} (m : PatchM X) :
    Measurable fun u => factor (C u).val l τ s (X u) := by
  apply Finset.measurable_prod
  intro v _
  refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_)
    (otherM h hl (m v) (fun _ => m _))
  exact ((stepM.comp ((measurable_const.sub (errM _ ((m _).sub (m _)))).div_const _)).mul
    (stepM.comp ((measurable_const.sub (errM _ ((m _).sub (m _)))).div_const _))).mul
    (stepM.comp ((((crossM ((m _).sub (m _)) ((m _).sub (m _))).div_const _).sub_const _).div_const _))

end Orient.Rec.Fibre
