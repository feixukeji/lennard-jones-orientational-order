import Order.RateCloud
import Order.ShiftWinding
import Order.ShiftSelection

noncomputable section
open LJ LJ.Local Real Set
open scoped Classical
namespace Orient.Swap.End
open Concrete

def centreShift (p q : Period) (w : Plane) := recenter q w-recenter p w

lemma fold_shift (p q : Period) (w : Plane) :
    q.fold w = p.fold w + centreShift p q w := by
  unfold centreShift recenter
  abel

lemma revert_shift (p q : Period) (w : Plane) :
    centreShift q p w = -centreShift p q w := (neg_sub ..).symm

variable {L : ℝ} {z w : Plane} {X C A : Cloud} {p q : Period}

lemma lifted_shift (h : RateCloud L z X p) (g : RateCloud L z X q) (hw : ‖w-z‖ ≤ 10*L)
    {x : Plane × Bits} (hx : x ∈ X) :
    liftAt q (q.fold w) (q.wrap x.1) = liftAt p (p.fold w) (p.wrap x.1) + centreShift p q w := by
  rw [g.lift hw hx,h.lift hw hx,centreShift]
  abel

lemma support_at_wrap (p : Period) (X : Cloud) (x t : Plane) :
    t + p.wrap x ∈ support p X ↔ t + x ∈ support p X := by
  obtain ⟨i,hi⟩ := wrap_lift p x
  have eq : t+x = t+p.wrap x+p.shift i := by rw [add_assoc,← hi]
  rw [eq]
  constructor
  · exact fun m => support_shift m _
  intro m
  simpa only [p.shift_neg,← sub_eq_add_neg,add_sub_cancel_right] using support_shift m (-i)

lemma RateCloud.trigger_view (h : RateCloud L z X p) {x : Plane × Bits} (hx : x ∈ X)
    {u : Plane} (hu : ‖u‖ ≤ L) :
    u + p.wrap x.1 ∈ support p (down p X) ↔ u+x.1 ∈ X.image Prod.fst := by
  rw [support_at_wrap]
  apply h.supported
  rw [add_sub_assoc]
  exact (norm_add_le _ _).trans (by linarith only [hu,h.near _ hx,h.pos])

lemma support_recenter (h : RateCloud L z X p) (g : RateCloud L z X q)
    (hw : ‖w-z‖ ≤ 10*L) {y : Plane} (d : ‖y-p.fold w‖ ≤ L) :
    y ∈ support p (down p X) ↔ y+centreShift p q w ∈ support q (down q X) := by
  let x := y-recenter p w
  have dx : ‖x-z‖ ≤ 12*L := by
    have eq : x-z = y-p.fold w+(w-z) := by unfold x recenter; abel
    rw [eq]
    exact (norm_add_le _ _).trans (by linarith only [d,hw,h.pos])
  have e := (h.translated dx w).trans (g.translated dx w).symm
  rw [show x+recenter p w = y from sub_add_cancel ..,
    show x+recenter q w = y+centreShift p q w by unfold x centreShift; abel] at e
  exact e

lemma clients_recenter {a : Params} {l : ℝ} {i : ℕ} {t : Plane}
    (h : RateCloud L z X p) (g : RateCloud L z X q) (hw : ‖w-z‖ ≤ 10*L)
    (hl : 0 < l) (small : 2*l ≤ L) (ts : TestScale a) :
    (∏ x ∈ down q X, (1-cap (a.cz*a.R i)
      ‖liftAt q (q.fold w) x.1-(t+centreShift p q w)‖ *
      trigger a l i (support q (down q X)) x)) =
    ∏ x ∈ down p X, (1-cap (a.cz*a.R i) ‖liftAt p (p.fold w) x.1-t‖ *
      trigger a l i (support p (down p X)) x) := by
  rw [down_rep q X,down_rep p X,Finset.prod_image g.injective,Finset.prod_image h.injective]
  refine Finset.prod_congr rfl fun x hx => ?_
  have eq : nearView (support p (down p X)) (support q (down q X)) (p.wrap x.1) (q.wrap x.1)
      (2*l) := fun u hu => (h.trigger_view hx (hu.trans small)).trans
        (g.trigger_view hx (hu.trans small)).symm
  have tEq : trigger a l i (support q (down q X)) (rep q x) =
      trigger a l i (support p (down p X)) (rep p x) := shifted_trigger hl ts eq.symm _
  change 1-cap (a.cz*a.R i) ‖liftAt q (q.fold w) (q.wrap x.1)-(t+centreShift p q w)‖ *
    trigger a l i (support q (down q X)) (rep q x) =
     1-cap (a.cz*a.R i) ‖liftAt p (p.fold w) (p.wrap x.1)-t‖ *
    trigger a l i (support p (down p X)) (rep p x)
  rw [tEq,lifted_shift h g hw hx,add_sub_add_right_eq_sub]

def slide (a : Params) (i : ℕ) (d : Plane) (P : Patch) : Patch :=
  fun v => if v ∈ extend (patch (a.R i) true) then P v+d else P v

lemma slide_restore (a : Params) (i : ℕ) (d : Plane) (P : Patch) :
    slide a i (-d) (slide a i d P) = P := by
  funext v; unfold slide; split <;> simp

def slideEquiv (a : Params) (i : ℕ) (d : Plane) : Patch ≃ Patch where
  toFun := slide a i d
  invFun := slide a i (-d)
  left_inv := slide_restore a i d
  right_inv P := by simpa only [neg_neg] using slide_restore a i (-d) P

end Orient.Swap.End
