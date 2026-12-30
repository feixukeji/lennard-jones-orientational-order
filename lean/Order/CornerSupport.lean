import Order.CornerWeights
import Order.FaceVariance

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Faces

variable {l q : ℝ} {S : Config} {a b c d e f : Plane}

lemma valid.corners_card (h : valid l q S a b c) : (corners a b c).card = 3 := by
  obtain ⟨_,_,_,ab,ac,bc⟩ := h
  simp [corners,ab.1.symm,ac.1.symm,bc.1.symm]

lemma common_support (hl : 0 < l) (hq : q ≤ 1/100)
    (left : valid l q S a b c) (right : valid l q S d e f)
    {z : Plane} {A B C D : ℝ} (ha : 0 < A) (hb : 0 < B) (sum : A+B < 1)
    (point : z-a = A • (b-a)+B • (c-a))
    (hc : 0 < C) (hd : 0 < D) (sum' : C+D < 1) (point' : z-d = C • (e-d)+D • (f-d)) :
    corners a b c = corners d e f := by
  let X := corners a b c
  let Y := corners d e f
  let I := X ∪ Y
  have card : I.card ≤ 6 :=
    (card_union_le X Y).trans_eq (by rw [show X.card = 3 from left.corners_card,
      show Y.card = 3 from right.corners_card])
  obtain ⟨u,un,us,um,uc⟩ := corner_weights ha hb sum point I subset_union_left
  obtain ⟨v,vn,vs,vm,vc⟩ := corner_weights hc hd sum' point' I subset_union_right
  have good (x) (hx : x ∈ I) : Good l q S.val x :=
    (mem_union.mp hx).elim (left.corners_good x) (right.corners_good x)
  have eq (x) (hx : x ∈ I) : u x-v x = 0 := by
    refine face_variance card hl (fun x => u x-v x) ?_ ?_
      (fun w hw t ht ne => good_lower hl hq (good w hw) (good t ht) ne) ?_ x hx
    · rw [sum_sub_distrib,um,vm,sub_self]
    · simp only [sub_smul,sum_sub_distrib,uc,vc,sub_self]
    intro w _ t _ pos
    rcases (mul_pos_iff.mp pos) with ⟨pw,pt⟩|⟨nw,nt⟩
    · exact left.corners_upper hl hq w ((us w).mp ((vn w).trans_lt (sub_pos.mp pw)))
        t ((us t).mp ((vn t).trans_lt (sub_pos.mp pt)))
    exact right.corners_upper hl hq w ((vs w).mp ((un w).trans_lt (sub_neg.mp nw)))
      t ((vs t).mp ((un t).trans_lt (sub_neg.mp nt)))
  ext x
  constructor
  · intro hx
    have same := sub_eq_zero.mp (eq x (mem_union_left _ hx))
    exact (vs x).mp (same ▸ (us x).mpr hx)
  intro hx
  have same := sub_eq_zero.mp (eq x (mem_union_right _ hx))
  exact (us x).mp (same.symm ▸ (vs x).mpr hx)

end Orient.Faces
