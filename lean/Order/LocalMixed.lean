import Order.SeamMasks
import Orient.Rec.Period

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

def rootSum (f : Cloud → Plane × Bits → ℝ) (X Y : Cloud) := ∑ x ∈ Y, f X x

def localRoot (p : Period) (d : ℝ) (f : Cloud → Plane × Bits → ℝ) :=
  ∀ X Y : Cloud, (∀ x ∈ X ∪ Y, x.1 ∈ p.domain) → ∀ x : Plane × Bits,
    Agree p x.1 d X Y → f X x = f Y x

private lemma root_away {p : Period} {r : ℝ} {f : Cloud → Plane × Bits → ℝ}
    (loc : localRoot p r f) {A Y : Cloud} (dom : ∀ u ∈ A ∪ Y, u.1 ∈ p.domain)
    {x : Plane × Bits} (far : ∀ y ∈ A, r < sepDist p x.1 y.1) :
    f (A ∪ Y) x = f Y x := by
  refine loc _ _ ?_ x ?_
  · rwa [Finset.union_assoc, Finset.union_idempotent]
  rintro y ⟨v, hv⟩
  have out : y ∉ A := by
    intro hy
    rw [add_sub_right_comm] at hv
    have dist := (p.sep_le y.1 x.1 v).trans hv
    rw [p.sep_symm] at dist
    exact (far y hy).not_ge dist
  simp only [Finset.mem_union, out, false_or]

lemma root_mixed {p : Period} {d : ℝ} {f : Cloud → Plane × Bits → ℝ}
    (loc : localRoot p (d/4) f) {A C F : Cloud}
    (dom : ∀ x ∈ A ∪ (C ∪ F), x.1 ∈ p.domain)
    (ha : Disjoint A (C ∪ F)) (hc : Disjoint C F)
    (far : ∀ x ∈ A, ∀ y ∈ F, d ≤ sepDist p y.1 x.1) (hd : 0 < d) :
    let H := fun X => rootSum f X X
    H (A ∪ (C ∪ F)) - H (C ∪ F) = H (A ∪ C) - H C := by
  let X := A ∪ (C ∪ F)
  have domAC : ∀ u ∈ A ∪ C, u.1 ∈ p.domain :=
    fun u hu => dom u (Finset.union_subset_union (Finset.Subset.refl A) Finset.subset_union_left hu)
  have domCF : ∀ u ∈ C ∪ F, u.1 ∈ p.domain :=
    fun u hu => dom u (Finset.mem_union_right _ hu)
  have dropA (x : Plane × Bits) (h : ∀ y ∈ A, d/4 < sepDist p x.1 y.1) :
      f X x = f (C ∪ F) x ∧ f (A ∪ C) x = f C x :=
    ⟨root_away loc dom h, root_away loc domAC h⟩
  have dropF (x : Plane × Bits) (h : ∀ y ∈ F, d/4 < sepDist p x.1 y.1) :
      f X x = f (A ∪ C) x ∧ f (C ∪ F) x = f C x := by
    unfold X
    rw [← Finset.union_assoc, Finset.union_comm (A ∪ C) F, Finset.union_comm C F]
    exact ⟨root_away loc (by rwa [Finset.union_comm, Finset.union_assoc]) h,
      root_away loc (by rwa [Finset.union_comm]) h⟩
  have onA : (∑ x ∈ A, f X x) = ∑ x ∈ A, f (A ∪ C) x := by
    refine Finset.sum_congr rfl fun x hx => (dropF x ?_).1
    intro y hy
    rw [p.sep_symm]
    linarith only [far x hx y hy, hd]
  have onF : (∑ x ∈ F, f X x) = ∑ x ∈ F, f (C ∪ F) x := by
    refine Finset.sum_congr rfl fun x hx => (dropA x ?_).1
    intro y hy
    linarith only [far y hy x hx, hd]
  have onC : (∑ x ∈ C, f X x) - (∑ x ∈ C, f (C ∪ F) x) =
      (∑ x ∈ C, f (A ∪ C) x) - ∑ x ∈ C, f C x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : ∀ y ∈ A, d/4 < sepDist p x.1 y.1
    · rw [(dropA x h).1, (dropA x h).2, sub_self, sub_self]
    push Not at h
    obtain ⟨y, hy, near⟩ := h
    have away : ∀ z ∈ F, d/4 < sepDist p x.1 z.1 := by
      intro z hz
      rw [p.sep_symm]
      linarith only [far y hy z hz, near, hd, p.sep_triangle z.1 x.1 y.1]
    rw [(dropF x away).1, (dropF x away).2]
  unfold X at onA onC onF
  simp only [rootSum, Finset.sum_union ha, Finset.sum_union hc,
    Finset.sum_union (ha.mono_right Finset.subset_union_left)]
  linarith only [onA, onC, onF]

private lemma root_trim (f : Cloud → Plane × Bits → ℝ) (X : Cloud) {B F Z : Cloud}
    (dis : Disjoint B F) (sub : Z ⊆ F) :
    rootSum f X (B ∪ F) - rootSum f X (B ∪ Z) = rootSum f X (F \ Z) := by
  unfold rootSum
  rw [Finset.sum_union dis, Finset.sum_union (dis.mono_right sub),
    add_sub_add_left_eq_sub, sub_eq_iff_eq_add, Finset.sum_sdiff sub]

theorem layout_roots {p : Period} {d η L : ℝ} {f : Cloud → Plane × Bits → ℝ}
    (loc : localRoot p (d/4) f) {s : Parts} {z : Plane}
    (h : Layout s p z η d L) (hd : 0 < d) {Z : Cloud} (sub : Z ⊆ s.F) :
    let H := fun X => rootSum f X X
    rootSum f s.whole (s.base ∪ Z) =
      H s.ann + (H (s.D ∪ s.I)-H s.I) + (rootSum f (s.O ∪ s.F) (s.O ∪ Z)-H s.O) := by
  obtain ⟨dd, di, dm, dof⟩ := h.apart
  have dis : Disjoint (s.I ∪ s.M) (s.O ∪ s.F) :=
    Finset.disjoint_union_left.mpr ⟨di.mono_right Finset.subset_union_right, dm⟩
  have dom : ∀ x ∈ (s.I ∪ s.M) ∪ (s.O ∪ s.F), x.1 ∈ p.domain := by
    rw [Finset.union_assoc]
    exact fun x hx => h.dom x (Finset.mem_union_right _ hx)
  have inner := root_mixed loc h.dom dd di h.farD hd
  have outer := root_mixed loc dom dis dof h.farF hd
  rw [Finset.union_assoc s.I s.M] at outer
  have full : rootSum f s.whole s.whole = rootSum f s.ann s.ann +
      (rootSum f (s.D ∪ s.I) (s.D ∪ s.I) - rootSum f s.I s.I) +
      (rootSum f (s.O ∪ s.F) (s.O ∪ s.F) - rootSum f s.O s.O) := by
    dsimp only [Parts.whole, Parts.ann] at inner outer ⊢
    linarith only [inner, outer]
  have removed : rootSum f s.whole (s.F \ Z) = rootSum f (s.O ∪ s.F) (s.F \ Z) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have xf := (Finset.mem_sdiff.mp hx).1
    have drop : f s.whole x = f (s.I ∪ (s.M ∪ (s.O ∪ s.F))) x := by
      refine root_away loc h.dom fun y hy => ?_
      have dist := h.farD y hy x (Finset.mem_union_right _ (Finset.mem_union_right _ xf))
      linarith only [hd, dist]
    rw [drop, ← Finset.union_assoc]
    refine root_away loc dom fun y hy => ?_
    linarith only [hd, h.farF y hy x xf]
  have db : Disjoint s.base s.F := Finset.disjoint_union_left.mpr
    ⟨dd.mono_right (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans Finset.subset_union_right)),
      Finset.disjoint_union_left.mpr ⟨dis.mono_right Finset.subset_union_right, dof⟩⟩
  have trim := root_trim f s.whole db sub
  rw [s.base_union] at trim
  dsimp only
  linarith only [full, removed, trim, root_trim f (s.O ∪ s.F) dof sub]

end Orient.Swap.End
