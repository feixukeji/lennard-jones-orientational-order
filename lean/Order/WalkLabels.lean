import Order.ShellAgreement
import Order.LabelDistance

/-! Take the centre from one chart for each lattice label. Every
short overlap agrees, since an alternative centre lies in the interior
image and the two associated labels must coincide. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

variable {R : ℕ} {S : Set Plane} {l e δ ε α : ℝ} {c t : Plane} {F : Plane → Plane}
  {v w : Lattice} {P W : Patch}

lemma chart_coincidence (hr : 1000000 ≤ R) (hl : 0 < l) (le : l ≤ 1)
    (he : 0 ≤ e) (eps : 0 ≤ ε) (acc : 10^8*ε ≤ δ) (prec : 10^18*e ≤ δ) (small : δ ≤ l)
    (drift : ∀ y ∈ S, ‖F y-y‖ ≤ ε*‖y-c‖)
    (a : walkZone R v) (b : walkZone R w) (d : rad (w-v) ≤ walkRadius R/4)
    (g : reachesSite R l e c S F (idealMotion t α l) v P)
    (h : reachesSite R l e c S F (idealMotion t α l) w W) : P w = W w := by
  obtain ⟨p,u,k,hk,left⟩ := g
  obtain ⟨q,r,m,hm,right⟩ := h
  have first := sample_error hr hl le he eps acc prec drift hk a p u left (z := w) (by omega)
  have second := sample_error hr hl le he eps acc prec drift hm b q r right (z := w)
    (by simp [rad])
  have size : (R:ℝ) ≤ 513*(walkRadius R:ℝ) := by exact_mod_cast (walk_bounds hr).2.2
  have gap : ‖P w-W w‖ ≤ (walkRadius R:ℝ)*l/100 := by
    rw [norm_sub_rev] at second
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add first second).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_right size hl.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hl.le]
  have near := (p.facts (walk_bounds hr).1 hl (w := w) (grid_mem.mpr (by omega))).1
  obtain ⟨y,hy,eq⟩ := q.covers _ near gap
  have same := label_distance hr hl he (prec.trans small) a b hk hm p q left right d
    (show rad (y-w) ≤ walkRadius R/4 from (le_max_left ..).trans hy) eq.symm
  exact eq.symm.trans (congrArg W same.symm)

theorem walk_labels (hr : 1000000 ≤ R) (hl : 0 < l) (le : l ≤ 1)
    (he : 0 ≤ e) (eps : 0 ≤ ε) (acc : 10^8*ε ≤ δ) (prec : 10^18*e ≤ δ) (small : δ ≤ l)
    (drift : ∀ y ∈ S, ‖F y-y‖ ≤ ε*‖y-c‖)
    (reach : ∀ x, walkZone R x → ∃ W, reachesSite R l e c S F (idealMotion t α l) x W) :
    ∃ A : Patch,
      (∀ x, walkZone R x → A x ∈ S ∧ alongBand R l c (A x)) ∧
      (∀ x, walkZone R x → (∀ i, walkZone R (x+eu i)) →
        Fibre.Spokes l (A x) (Fibre.fan A x) 0.003) ∧
      Set.InjOn A {x | walkZone R x} ∧
      (∀ x, walkZone R x → ‖A x-idealMotion t α l x‖ ≤ δ*R/1000000) ∧
      (∀ x, walkZone R x → walkZone R (x+(1,0)) →
        ∀ W, reachesSite R l e c S F (idealMotion t α l) x W →
        A x = W x ∧ A (x+(1,0)) = W (x+(1,0))) := by
  choose! Q spec using reach
  let A : Patch := fun x => Q x x
  have hn := (walk_bounds hr).1
  have eq (x) (hx : walkZone R x) (U) (hu : reachesSite R l e c S F (idealMotion t α l) x U)
      (y) (hy : walkZone R y) (d : rad (y-x) ≤ 1) : A y = U y :=
    (chart_coincidence hr hl le he eps acc prec small drift hx hy (by omega) hu (spec y hy)).symm
  refine ⟨A,fun x hx => ⟨(spec x hx).1.here,(spec x hx).2.1⟩,?_,?_,?_,?_⟩
  · intro x hx inside
    have same : Fibre.fan A x = Fibre.fan (Q x) x := by
      funext i
      apply eq x hx _ (spec x hx) _ (inside i)
      rw [add_sub_cancel_left]
      exact (le_max_left _ _).trans (Rigid.hex_one.mpr ⟨i,rfl⟩).le
    rw [same]
    exact ((spec x hx).1.facts hn hl (w := x) (by simp [grid_mem,rad])).2.2.2
  · intro x hx y hy same
    obtain ⟨p,_,k,hk,left⟩ := spec x hx
    obtain ⟨q,_,m,hm,right⟩ := spec y hy
    exact label_distance hr hl he (prec.trans small) hx hy hk hm p q left right
      (x := x) (y := y) (by simp [rad]) (by simp [rad]) same
  · intro x hx
    obtain ⟨p,u,k,hk,left⟩ := spec x hx
    exact sample_error (P := Q x) (z := x) hr hl le he eps acc prec drift hk hx p u left
      (by simp [rad])
  intro x hx h U hu
  exact ⟨eq x hx U hu x hx (by simp [rad]),eq x hx U hu _ h (by simp [rad])⟩

end Orient.Rec
