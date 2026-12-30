import Order.DualCore
import Order.TorusPrimitive
import Order.TwoCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A version of the tree and dual tree argument of §4.2. Work on the
uniform subdivision of the torus. Edges inside a leaf and the chosen
tree edges are fixed. A discrepancy between two assignments cannot end
at a face. An even subcollection of discrepancies is a closed mod-two
cochain, determined by two periods. No commutativity is required of the
assignments being compared. -/
noncomputable section
open Finset
open scoped Classical
namespace Orient.Rec.Fibre

variable {N : ℕ} [NeZero N]

def endpoint (e : Bonds N) := if e.2 then North e.1 else East e.1

def Determines (frozen : Finset (Bonds N)) :=
  ∀ g : Grid N → ZMod 2, (∀ e ∈ frozen, g (endpoint e) = g e.1) →
    ∀ e : Bonds N, g (endpoint e) = g e.1

private def currents (F : Finset (Bonds N)) : Set (Bonds N → ZMod 2) :=
  {f | ClosedGrid f ∧ ∀ e ∈ F, f e = 0}

omit [NeZero N] in
private lemma currents_sub {F : Finset (Bonds N)} (f) (hf : f ∈ currents F)
    (g) (hg : g ∈ currents F) : f-g ∈ currents F := by
  refine ⟨fun v => ?_,fun e he => by simp [hf.2 e he,hg.2 e he]⟩
  simp only [Pi.sub_apply]
  rw [sub_add_sub_comm,sub_add_sub_comm (f (v,true)),hf.1 v,hg.1 v]

private lemma zero_current {F : Finset (Bonds N)} (h : Determines F)
    {f : Bonds N → ZMod 2} (m : f ∈ currents F)
    (x : ∑ i : ZMod N, f ((i,0),false) = 0)
    (y : ∑ i : ZMod N, f ((0,i),true) = 0) : f = 0 := by
  obtain ⟨g,t⟩ := grid_primitive f m.1 x y
  have e (a : Bonds N) : f a = g (endpoint a) - g a.1 := by
    rcases a with ⟨v,_|_⟩
    · exact (t v).1
    exact (t v).2
  have eq := h g fun a ha => sub_eq_zero.mp ((e a).symm.trans (m.2 a ha))
  exact funext fun a => (e a).trans (sub_eq_zero.mpr (eq a))

private theorem current_count {F : Finset (Bonds N)} (h : Determines F) :
    Fintype.card (currents F) ≤ 4 := by
  let P := fun f : currents F =>
    (∑ i : ZMod N, f.val ((i,0),false), ∑ i : ZMod N, f.val ((0,i),true))
  have inj : Function.Injective P := by
    intro f g eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Subtype.ext (sub_eq_zero.mp (zero_current h
      (currents_sub f.val f.property g.val g.property)
      (by simp only [Pi.sub_apply,sum_sub_distrib,a,sub_self])
      (by simp only [Pi.sub_apply,sum_sub_distrib,b,sub_self])))
  exact (Fintype.card_le_of_injective _ inj).trans (by simp [ZMod.card])

def faceL (e : Bonds N) : Grid N :=
  if e.2 then (e.1.1-1,e.1.2) else e.1

def faceR (e : Bonds N) : Grid N :=
  if e.2 then e.1 else (e.1.1,e.1.2-1)

lemma facesL (v : Grid N) :
    univ.filter (fun e : Bonds N => faceL e = v) = {(v,false),(East v,true)} := by
  ext ⟨⟨x,y⟩,b⟩
  cases b <;> simp [faceL,East,Prod.ext_iff,sub_eq_iff_eq_add]

lemma facesR (v : Grid N) :
    univ.filter (fun e : Bonds N => faceR e = v) = {(v,true),(North v,false)} := by
  ext ⟨⟨x,y⟩,b⟩
  cases b <;> simp [faceR,North,Prod.ext_iff,sub_eq_iff_eq_add]

def BadEdges {α : Type} (f g : Bonds N → α) := univ.filter fun e => f e ≠ g e

def FaceRule {α : Type} (f g : Bonds N → α) :=
  ∀ v : Grid N, let s := BadEdges f g;
    (s.filter (fun e => faceL e = v)).card + (s.filter (fun e => faceR e = v)).card ≠ 1

private lemma closed_of_sums (u : Bonds N → ZMod 2)
    (eq : ∀ v, ∑ e ∈ univ.filter (fun e => faceL e = v), u e =
      ∑ e ∈ univ.filter (fun e => faceR e = v), u e) : ClosedGrid u := by
  intro v
  have h := eq v
  rw [facesL,facesR,sum_insert (by simp),sum_insert (by simp),sum_singleton,sum_singleton] at h
  exact h

private lemma discrepancy {α : Type} {f g : Bonds N → α}
    (rule : FaceRule f g) (ne : f ≠ g) :
    ∃ u : Bonds N → ZMod 2, u ≠ 0 ∧ ClosedGrid u ∧ ∀ a, f a = g a → u a = 0 := by
  have e : (BadEdges f g).Nonempty := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨u,nu,m,eq⟩ := even_core (BadEdges f g) e (@faceL N) (@faceR N) rule
  exact ⟨u,nu,closed_of_sums u eq,fun a ha => m a fun b => (mem_filter.mp b).2 ha⟩

theorem dual_torus {F : Finset (Bonds N)} (h : Determines F) :
    ∃ s : Finset (Bonds N), s.card ≤ 2 ∧ ∀ {α : Type} (f g : Bonds N → α),
      FaceRule f g → (∀ e ∈ F, f e = g e) → (∀ e ∈ s, f e = g e) → f = g := by
  have z : (0 : Bonds N → ZMod 2) ∈ currents F :=
    ⟨by intro v; simp,fun _ _ => rfl⟩
  obtain ⟨s,c,t⟩ := two_coordinates (currents F) z (currents_sub (F := F)) (current_count h)
  refine ⟨s,c,?_⟩
  intro α f g rule base extra
  by_contra ne
  obtain ⟨u,nu,cl,m⟩ := discrepancy rule ne
  exact nu (t u ⟨cl,fun a ha => m a (base a ha)⟩ (fun a ha => m a (extra a ha)))

end Orient.Rec.Fibre
