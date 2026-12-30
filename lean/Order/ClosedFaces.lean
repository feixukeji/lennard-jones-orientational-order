import Order.CornerSupport
import Mathlib.Analysis.Convex.Combination

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Faces

private lemma closed_weights {S I : Finset Plane} {z : Plane}
    (sub : S ⊆ I) (hz : z ∈ convexHull ℝ (S : Set Plane)) :
    ∃ u : Plane → ℝ, (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≠ 0 → x ∈ S) ∧
      ∑ x ∈ I, u x = 1 ∧ ∑ x ∈ I, u x • x = z := by
  obtain ⟨w, hn, hm, hc⟩ := Finset.mem_convexHull'.mp hz
  let u (x : Plane) := if x ∈ S then w x else 0
  have off (x) (_ : x ∈ I) (h : x ∉ S) : u x = 0 := ite_eq_right h
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold u
    split
    · exact hn x ‹x ∈ S›
    exact le_rfl
  · intro x h
    by_contra hx
    exact h (ite_eq_right hx)
  · rw [← sum_subset sub off]
    exact (sum_congr rfl fun x hx => show u x = w x from ite_eq_left hx).trans hm
  · rw [← sum_subset sub (fun x hi hx => by rw [off x hi hx, zero_smul])]
    exact (sum_congr rfl fun x hx => by rw [show u x = w x from ite_eq_left hx]).trans hc

theorem closed_intersection {l : ℝ} (hl : 0 < l) (A B : Finset Plane)
    (size : (A ∪ B).card ≤ 6)
    (low : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → 99/100*l^2 ≤ ‖x-y‖^2)
    (left : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖^2 ≤ 101/100*l^2)
    (right : ∀ x ∈ B, ∀ y ∈ B, ‖x-y‖^2 ≤ 101/100*l^2) :
    convexHull ℝ (A : Set Plane) ∩ convexHull ℝ (B : Set Plane) ⊆
      convexHull ℝ ((A : Set Plane) ∩ (B : Set Plane)) := by
  rintro z ⟨ha, hb⟩
  obtain ⟨u, un, us, um, uc⟩ := closed_weights (I := A ∪ B) subset_union_left ha
  obtain ⟨v, vn, vs, vm, vc⟩ := closed_weights (I := A ∪ B) subset_union_right hb
  have eq : ∀ x ∈ A ∪ B, u x - v x = 0 := by
    refine face_variance size hl (fun x => u x - v x) ?_ ?_ low ?_
    · rw [sum_sub_distrib, um, vm, sub_self]
    · simp only [sub_smul, sum_sub_distrib, uc, vc, sub_self]
    intro x _ y _ pos
    rcases mul_pos_iff.mp pos with ⟨px, py⟩ | ⟨nx, ny⟩
    · exact left x (us x ((vn x).trans_lt (sub_pos.mp px)).ne')
        y (us y ((vn y).trans_lt (sub_pos.mp py)).ne')
    exact right x (vs x ((un x).trans_lt (sub_neg.mp nx)).ne')
      y (vs y ((un y).trans_lt (sub_neg.mp ny)).ne')
  have off (x) (hx : x ∈ A ∪ B) (h : x ∉ A ∩ B) : u x = 0 := by
    by_contra ne
    exact h (mem_inter.mpr ⟨us x ne, vs x ((sub_eq_zero.mp (eq x hx)) ▸ ne)⟩)
  rw [← Finset.coe_inter]
  refine Finset.mem_convexHull'.mpr ⟨u, fun x _ => un x,
    (sum_subset inter_subset_union off).trans um, ?_⟩
  refine (sum_subset inter_subset_union ?_).trans uc
  intro x hx h
  rw [off x hx h, zero_smul]

end Orient.Faces
