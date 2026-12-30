import Order.ClosedFaces
import Orient.Design.Geometry

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Faces
open Concrete

private lemma good_lower_mem {l q : ℝ} {S : Config} {a b : Plane}
    (hl : 0 < l) (hq : q ≤ 1/100) (ha : Good l q S.val a)
    (hb : b ∈ S.val) (ne : a ≠ b) : 99/100*l^2 ≤ ‖a-b‖^2 := by
  by_cases short : ‖b-a‖ ≤ 13/10*l
  · exact (good_dist hl hq ha hb ⟨ne.symm, short⟩).1
  rw [norm_sub_rev]
  exact le_trans (by linarith only [sq_nonneg l])
    (pow_le_pow_left₀ (by positivity) (le_of_not_ge short) 2)

private lemma valid.corners_only {l q : ℝ} {S : Config} {a b c : Plane}
    (h : valid l q S a b c) (hl : 0 < l) (hq : q ≤ 1/100) :
    S.val ∩ convexHull ℝ (corners a b c : Set Plane) ⊆ (corners a b c : Set Plane) := by
  rintro x ⟨hx, hull⟩
  let A := corners a b c
  let B : Finset Plane := {x}
  have size : (A ∪ B).card ≤ 6 := by
    refine (card_union_le A B).trans ?_
    rw [show A.card = 3 from h.corners_card, show B.card = 1 from card_singleton x]
    decide
  have low (u) (hu : u ∈ A ∪ B) (v) (hv : v ∈ A ∪ B) (ne : u ≠ v) :
      99/100*l^2 ≤ ‖u-v‖^2 := by
    simp only [B, mem_union, mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact good_lower hl hq (h.corners_good u hu) (h.corners_good v hv) ne
    · subst v
      exact good_lower_mem hl hq (h.corners_good u hu) hx ne
    · subst u
      rw [norm_sub_rev]
      exact good_lower_mem hl hq (h.corners_good v hv) hx ne.symm
    exact (ne (hu.trans hv.symm)).elim
  have high (u) (hu : u ∈ B) (v) (hv : v ∈ B) : ‖u-v‖^2 ≤ 101/100*l^2 := by
    rw [mem_singleton.mp hu, mem_singleton.mp hv, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    positivity
  have inter := closed_intersection hl A B size low (h.corners_upper hl hq) high
  have singleton : x ∈ convexHull ℝ (B : Set Plane) := by simp [B]
  have meet := inter ⟨hull, singleton⟩
  obtain ⟨y, hy, he⟩ := convexHull_nonempty_iff.mp ⟨x, meet⟩
  exact (show y = x from mem_singleton.mp he) ▸ hy

theorem face_embed {l q : ℝ} {S : Config} {V : Finset Lattice} {P : Patch}
    (hl : 0 < l) (hq : q ≤ 1/100)
    (good : ∀ v ∈ V, Good l q S.val (P v))
    (short : ∀ v ∈ V, ∀ i : Fin 6, near l (P v) (P (v+eu i)) ∧
      near l (P (v+eu i)) (P (v+eu (i+1)))) :
    embedded V P S.val := by
  let F (i : Lattice × Fin 6) := corners (P i.1) (P (i.1+eu i.2)) (P (i.1+eu (i.2+1)))
  have face (i) (hi : i ∈ faces V) :
      valid l q S (P i.1) (P (i.1+eu i.2)) (P (i.1+eu (i.2+1))) := by
    obtain ⟨base, first, second⟩ := mem_filter.mp hi
    have hv := (mem_product.mp base).1
    exact ⟨good _ hv, good _ first, good _ second, (short _ hv i.2).1,
      (short _ hv (i.2+1)).1, (short _ hv i.2).2⟩
  simp only [embedded]
  intro i hi
  have left := face i hi
  constructor
  · simpa only [corners, coe_insert, coe_singleton] using left.corners_only hl hq
  intro j hj
  have right := face j hj
  have size : (F i ∪ F j).card ≤ 6 :=
    (card_union_le _ _).trans_eq (by rw [show (F i).card = 3 from left.corners_card,
      show (F j).card = 3 from right.corners_card])
  have all (x) (hx : x ∈ F i ∪ F j) : Good l q S.val x :=
    (mem_union.mp hx).elim (left.corners_good x) (right.corners_good x)
  have inter := closed_intersection hl (F i) (F j) size
    (fun x hx y hy => good_lower hl hq (all x hx) (all y hy))
    (left.corners_upper hl hq) (right.corners_upper hl hq)
  simpa only [F, corners, coe_insert, coe_singleton] using inter

end Orient.Faces
