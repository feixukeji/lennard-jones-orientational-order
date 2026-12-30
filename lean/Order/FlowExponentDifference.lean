import Order.FlowExponentGeometry
import Order.FlowExponentSmooth

/-! Estimate the difference of two faces. At far labels we telescope
through the common exterior, adding just one operation at each step. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Evo.Flow.Exponent
open Concrete Thin

variable {r : Run} {j k : ℕ} {p : Period} {z : Plane} {x : Args k}
  {σ : Fin k → Bits} {I J : Finset (Fin k)} {A : Cloud} {l : List (Op k)}
  {V : Correction}

private lemma telescope {α : Type} [DecidableEq α] (D : Finset α) (f : Finset α → ℝ)
    {b : ℝ} (h : ∀ T ⊆ D, ∀ a ∈ T, |f T - f (T.erase a)| ≤ b) :
    |f D - f ∅| ≤ (D.card:ℝ) * b := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have prev := ih fun T sub => h T (sub.trans (subset_insert _ _))
    have step := h _ (Finset.Subset.refl _) a (mem_insert_self _ _)
    rw [erase_insert ha] at step
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ (f D) _).trans ((add_le_add step prev).trans_eq (add_comm _ _))

lemma basic (s : Scale r j p) (hx : x ∈ SectorSpace.domain r p k)
    (reg : regional r j p z x σ I J A) (hl : legal l)
    (op : periodOp r p V l.length (2*r.B₀ j)) (B) :
    |diff p σ I J A V x l B| ≤ 4*r.B₀ j * flowTree p (positions x l) := by
  obtain ⟨_,_,_,dom,sep,dis⟩ := reg
  have b := s.base
  have nn : 0 ≤ 2*r.B₀ j := by positivity
  have left := face_bound s.eta hx sep dis dom hl nn op B
  have right := face_bound (I := I) (σ := σ) s.eta hx (Restrict.old_sep hx)
    (by simp) (by simp) hl nn op B
  exact (abs_sub _ _).trans ((add_le_add left right).trans_eq (by ring))

def farRate (r : Run) (j : ℕ) (p : Period) (z : Plane) (L : List Plane) :=
  8 * packing r.a * FlowTree.loss * r.B₀ j * (r.a.R j:ℝ)^2 * flowTree p (z::L)

lemma far_difference (s : Scale r j p) (hz : z ∈ p.domain)
    (hx : x ∈ SectorSpace.domain r p k) (reg : regional r j p z x σ I J A)
    (hl : legal l) (hi : l.length ≤ 7) (far : ∀ o ∈ l, outer r j p z x o.1)
    (op : periodOp r p V (l.length+1) (2*r.B₀ j)) (B) :
    |diff p σ I J A V x l B| ≤ farRate r j p z (positions x l) := by
  have size := counts s hz hx reg
  obtain ⟨sub,old,new,dom,sep,dis⟩ := reg
  have bn := s.base
  have ln := FlowTree.loss_pos
  have wt := FlowTree.pos p (z::positions x l)
  have pn := packing_nn r.a
  have nn : 0 ≤ 2*r.B₀ j := by positivity
  let b := 2*r.B₀ j * (FlowTree.loss * flowTree p (z::positions x l))
  have nb : 0 ≤ b := by unfold b; positivity
  let incoming (T : Cloud) := mixed l (face p σ J T V) x B
  let prior (T : Finset (Fin k)) := mixed l (face p σ (T ∪ J) ∅ V) x B
  have after : |incoming A - incoming ∅| ≤ (A.card:ℝ) * b := by
    refine telescope A incoming fun T hT a ha => ?_
    have inc : sites p σ x J ∪ T ⊆ sites p σ x J ∪ A :=
      union_subset_union (Finset.Subset.refl _) hT
    have sp : separated p r.a.η (sites p σ x J ∪ T) :=
      fun _ hu _ hv => sep _ (inc hu) _ (inc hv)
    have one := face_insertion s.eta hx sp (dis.mono_right hT) (fun _ hm => dom _ (hT hm))
      hl nn op a ha B
    exact one.trans (mul_le_mul_of_nonneg_left (far_move s hi far (new a (hT ha))) nn)
  have before : |prior (I \ J) - prior ∅| ≤ ((I \ J).card:ℝ) * b := by
    refine telescope (I \ J) prior fun T hT i hiT => ?_
    have out := (mem_sdiff.mp (hT hiT)).2
    have eq : (T ∪ J).erase i = T.erase i ∪ J := by
      ext a
      by_cases e : a = i <;> simp [e,out]
    have near := old i (hT hiT)
    have one := face_delete (σ := σ) s.eta hx hl nn op i (mem_union_left J hiT)
      (far_ne s far near) B
    rw [eq] at one
    exact one.trans (mul_le_mul_of_nonneg_left (far_move s hi far near) nn)
  unfold prior at before
  rw [sdiff_union_of_subset sub,empty_union] at before
  unfold diff
  refine (abs_sub_le _ (incoming ∅) _).trans ((add_le_add after
    ((abs_sub_comm _ _).le.trans before)).trans ?_)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right size nb).trans ?_
  unfold b farRate
  rw [show 2 * packing r.a * (r.a.R j:ℝ)^2 *
      (2*r.B₀ j * (FlowTree.loss * flowTree p (z::positions x l))) =
    4 * packing r.a * FlowTree.loss * r.B₀ j * (r.a.R j:ℝ)^2 *
      flowTree p (z::positions x l) by ring]
  gcongr
  norm_num

end Orient.Evo.Flow.Exponent
