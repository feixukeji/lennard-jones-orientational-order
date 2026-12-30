import Order.SeamDomain
import Order.StarShift

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

private lemma view_shift {p : Period} {X : Cloud} {x : Plane} (dom : x ∈ p.domain)
    (z t : Plane) : t+x ∈ support p X ↔ t+liftAt p z x ∈ support p X := by
  obtain ⟨v,eq⟩ := wrap_lift p (liftAt p z x)
  rw [wrap_liftAt z dom] at eq
  rw [eq,← add_assoc]
  refine ⟨fun m => support_shift m v,fun m => ?_⟩
  simpa only [shift_neg,← sub_eq_add_neg,add_sub_cancel_right] using support_shift m (-v)

private lemma view_lift {p : Period} {X : Cloud} {z y : Plane}
    (dom : ∀ a ∈ X, a.1 ∈ p.domain) (near : ‖y-z‖ ≤ p.L/8) :
    y ∈ support p X ↔ y ∈ (up p z X).image Prod.fst := by
  rw [up,Finset.image_image,Finset.mem_image]
  constructor
  · intro m
    obtain ⟨a,ha,ea⟩ := Code.support_wrap m
    refine ⟨a,ha,?_⟩
    change liftAt p z a.1 = y
    rw [ea,lift_wrap near]
  rintro ⟨a,ha,eq⟩
  change liftAt p z a.1 = y at eq
  rw [← eq]
  exact in_support ha (dom a ha) z

private lemma view_ball {L : ℝ} {p : Period} {z y t : Plane}
    (hp : 100*L ≤ p.L) (hl : 0 < L) (center : ‖y-z‖ ≤ 9*L) (ht : ‖t‖ ≤ L) :
    ‖t+y-z‖ ≤ p.L/8 := by
  rw [add_sub_assoc]
  exact (norm_add_le t (y-z)).trans ((add_le_add ht center).trans (by linarith only [hp,hl]))

private lemma view_center {η d L : ℝ} {s : Parts} {p : Period} {z : Plane}
    (h : Layout s p z η d L) {x : Plane × Bits} (hx : x ∈ s.base) :
    ‖liftAt p z x.1-z‖ ≤ 9*L := by
  exact h.small (liftAt p z x.1,x.2) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

theorem layout_view {η d L : ℝ} {s : Parts} {p : Period} {z : Plane}
    (h : Layout s p z η d L) (hp : 100*L ≤ p.L) (hl : 0 < L)
    {X : Cloud} (sub : X ⊆ s.base) {x : Plane × Bits} (hx : x ∈ X) :
    nearView (support p X) (↑((up p z X).image Prod.fst) : Set Plane) x.1 (liftAt p z x.1) L := by
  have base : s.base ⊆ s.whole := by rw [← s.base_union]; exact Finset.subset_union_left
  have dom (y : Plane × Bits) (hy : y ∈ X) : y.1 ∈ p.domain := h.dom y (base (sub hy))
  intro t ht
  have near := view_ball hp hl (view_center h (sub hx)) ht
  exact (view_shift (X := X) (dom x hx) z t).trans ((view_lift dom near).trans Finset.mem_coe.symm)

end Orient.Swap.End
