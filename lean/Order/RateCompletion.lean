import Order.RateMatch

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Swap.End
open Concrete

variable {a : Params} {i : ℕ} {L : ℝ} {z w : Plane} {C A : Cloud} {P f : Patch}
  {p q : Period}

lemma down_disjoint (h : RateCloud L z (C ∪ A) p) (d : Disjoint C A) :
    Disjoint (down p C) (down p A) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨c,hc,ec⟩ := mem_image.mp hx
  obtain ⟨b,hb,eb⟩ := mem_image.mp hy
  have eq : c = b := h.injective (mem_union_left _ hc) (mem_union_right _ hb) (ec.trans eb.symm)
  exact Finset.disjoint_left.mp d hc (eq.symm ▸ hb)

lemma slide_completion (h : RateCloud L z (C ∪ A) p) (k : RateCloud L z (C ∪ A) q)
    (hw : ‖w-z‖ ≤ 10*L) (hr : 0 < a.R i) (lab : f ∈ labels a i C)
    (sep : separated none a.η (C ∪ A)) (dis : Disjoint C A)
    (m : P ∈ completions a i p (channelAt a i p w C f) (down p A) true) :
    slide a i (centreShift p q w) P ∈
      completions a i q (channelAt a i q w C f) (down q A) true := by
  let d := centreShift p q w
  let G := slide a i d P
  let V := patch (a.R i) true
  have eq (v) (hv : v ∈ extend V) : G v = P v+d := ite_eq_left hv
  have mh := match_band (h.sub subset_union_left) (k.sub subset_union_left) hw lab
  obtain ⟨_,_,_,ina,out,fix,assigned,_,off,inj,emb,area⟩ := m
  obtain ⟨e,ee⟩ := (k.sub subset_union_left).label_equiv a i
  have label : repLabel a i q f ∈ labels a i (down q C) := by
    rw [← show (e ⟨f,lab⟩).val = repLabel a i q f from ee _]
    exact (e _).property
  have step (v) (hv : v ∈ extend V) :
      ∃ x ∈ C ∪ A, liftAt p (p.fold w) (rep p x).1 = P v ∧
        (rep p x ∈ down p A ↔ rad v < 5*a.R i) ∧ (v ∈ V → ∀ j ∈ x.2, a.topBit i < j) := by
    obtain ⟨y,hy,ey,rest⟩ := assigned v hv
    change y ∈ down p C ∪ down p A at hy
    rw [← down_union,down_rep] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,ey,rest⟩
  refine ⟨by rw [show (channelAt a i q w C f).2.1 = down q C from rfl,← down_union]
             exact k.separation sep,
    down_disjoint k dis,label,?_,?_,?_,?_,by simp,?_,?_,?_,?_⟩
  · intro y hy
    rw [down_rep] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (match_polygon h k hw hr lab (mem_union_right _ hx)).mpr
      (ina _ (mem_image_of_mem (rep p) hx))
  · intro y hy
    change y ∈ down q C at hy
    rw [down_rep] at hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨(q.wrap_spec _).1,fun bad => (out _ (mem_image_of_mem (rep p) hx)).2
      ((match_polygon h k hw hr lab (mem_union_left _ hx)).mp bad)⟩
  · intro v hv
    exact (eq v (in_extended (Rec.collar_patch hv))).trans
      ((congrArg (· + d) (fix _ hv)).trans (mh v hv).symm)
  · intro v hv
    obtain ⟨x,hx,ex,inA,bits⟩ := step v hv
    obtain ⟨shift,mem⟩ := match_assignment h k hw hx
    refine ⟨rep q x,?_,shift.trans ((congrArg (·+d) ex).trans (eq _ hv).symm),mem.trans inA,bits⟩
    change rep q x ∈ down q C ∪ down q A
    rw [← down_union]
    exact mem_image_of_mem (rep q) hx
  · exact fun v hv => (ite_eq_right hv).trans (off v hv)
  · intro u hu v hv e
    exact inj hu hv (add_right_cancel ((eq u hu).symm.trans (e.trans (eq v hv))))
  · change embedded V P (support p (down p C ∪ down p A)) at emb
    change embedded V G (support q (down q C ∪ down q A))
    rw [← down_union] at emb ⊢
    refine shifted_mesh (x := z+recenter p w) (d := 9*L) (fun _ m => eq _ (in_extended m))
      ?_ ?_ emb
    · intro v hv
      obtain ⟨x,hx,ex,_⟩ := step v (in_extended hv)
      change liftAt p (p.fold w) (p.wrap x.1) = P v at ex
      rw [← ex,h.lift hw hx,add_sub_add_right_eq_sub]
      exact h.near x hx
    intro y hy
    let u := y-recenter p w
    have radius : ‖u-z‖ ≤ 12*L := by
      rw [show u-z = y-(z+recenter p w) by unfold u; abel]
      linarith only [hy,h.pos]
    have both := (h.translated radius w).trans (k.translated radius w).symm
    rw [show u+recenter p w = y from sub_add_cancel ..,
      show u+recenter q w = y+d by unfold u d centreShift; abel] at both
    exact both
  have hit (v) (hv : v ∈ Concrete.boundary (5*a.R i)) : G v = P v+d := by
    have := boundary_iff.mp hv
    exact eq _ (in_extended (in_patch (by omega) (by omega)))
  exact area.trans_eq (shifted_contour (by omega) hit).2.symm

end Orient.Swap.End
