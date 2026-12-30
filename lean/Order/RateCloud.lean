import Order.TriggerShift
import Order.SeamDomain
import Order.ShellBand

/-! Identification of a small cloud with its representatives on a
torus. In a neighbourhood of the cloud we retain a common lift, even
when the integration centre crosses a fundamental-domain boundary. -/
noncomputable section
open LJ LJ.Local Real Set
open scoped Classical
namespace Orient.Swap.End
open Concrete

def rep (p : Period) (x : Plane × Bits) := (p.wrap x.1,x.2)
def recenter (p : Period) (w : Plane) := p.fold w-w

structure RateCloud (L : ℝ) (z : Plane) (X : Cloud) (p : Period) : Prop where
  pos : 0 < L
  large : 100*L ≤ p.L
  near : ∀ x ∈ X, ‖x.1-z‖ ≤ 9*L

variable {L : ℝ} {z w : Plane} {X C A : Cloud} {p q : Period}

lemma down_rep (p : Period) (X : Cloud) : down p X = X.image (rep p) := rfl

lemma down_dom (p : Period) (X : Cloud) (x) (h : x ∈ down p X) : x.1 ∈ p.domain := by
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
  exact (p.wrap_spec _).1

lemma shift_repr (p : Period) (w : Plane) : recenter p w = p.shift (-(p.index w)) := by
  rw [recenter,Period.fold,p.shift_neg]; abel

lemma short_lift {x : Plane} (d : ‖x-w‖ ≤ 3*p.L/10) :
    liftAt p (p.fold w) (p.wrap x) = x+recenter p w := by
  have g : Code.gauge p (x+recenter p w-p.fold w) < p.L/2 := by
    rw [recenter,show x+(p.fold w-w)-p.fold w=x-w by abel]
    exact (Code.gauge_bound p _).trans_lt (by linarith only [d,p.pos])
  have eq : p.wrap (x+recenter p w) = p.wrap x := by
    obtain ⟨i,h⟩ := (p.wrap_spec x).2
    rw [shift_repr]
    conv_lhs => rw [h,add_assoc,← p.shift_add,p.wrap_shift (p.wrap_spec x).1]
  rw [← eq,Rec.Fibre.lift_wrap,Code.liftAt_eq g]

namespace RateCloud

lemma sub (h : RateCloud L z X p) (a : A ⊆ X) : RateCloud L z A p :=
  ⟨h.pos,h.large,fun _ m => h.near _ (a m)⟩

lemma undo (h : RateCloud L z X p) : up p z (down p X) = X :=
  up_down fun x m => (h.near x m).trans (by linarith only [h.large,h.pos])

lemma inj (h : RateCloud L z X p) : InjOn p.wrap (↑(X.image Prod.fst) : Set Plane) := by
  intro x hx y hy eq
  have loc (v : Plane) (m : v ∈ X.image Prod.fst) : liftAt p z (p.wrap v) = v := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
    exact lift_wrap ((h.near _ hu).trans (by linarith only [h.large,h.pos]))
  exact (loc x hx).symm.trans ((congrArg (liftAt p z) eq).trans (loc y hy))

lemma injective (h : RateCloud L z X p) : InjOn (rep p) ↑X := by
  intro x hx y hy eq
  exact Prod.ext (h.inj (Finset.mem_image_of_mem Prod.fst hx)
    (Finset.mem_image_of_mem Prod.fst hy) (congrArg Prod.fst eq)) (Prod.mk.inj eq).2

lemma separation (h : RateCloud L z X p) {η : ℝ} (sep : separated none η X) :
    separated p η (down p X) := by
  intro u hu v hv ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  change η < sepDist p (p.wrap x.1) (p.wrap y.1)
  have room : 2*‖x.1-y.1‖ ≤ p.L := by
    have tri := norm_sub_le_norm_sub_add_norm_sub x.1 z y.1
    rw [norm_sub_rev z] at tri
    linarith only [tri,h.near _ hx,h.near _ hy,h.large,h.pos]
  rw [p.sep_wrap,p.sep_symm,Rec.short_sep room]
  exact sep x hx y hy (fun e => ne (by rw [e]))

lemma lift (h : RateCloud L z X p) (hw : ‖w-z‖ ≤ 10*L) {x : Plane × Bits} (hx : x ∈ X) :
    liftAt p (p.fold w) (p.wrap x.1) = x.1 + recenter p w := by
  refine short_lift ((norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_)
  rw [norm_sub_rev z]
  linarith only [hw,h.near x hx,h.large,h.pos]

lemma supported (h : RateCloud L z X p) {u : Plane} (d : ‖u-z‖ ≤ 12*L) :
    u ∈ support p (down p X) ↔ u ∈ X.image Prod.fst := by
  constructor
  · intro m
    obtain ⟨a,ha,eq⟩ := Code.support_wrap m
    have lift : liftAt p z a.1 = u := by
      rw [eq,lift_wrap (d.trans (by linarith only [h.large,h.pos]))]
    rw [← h.undo]
    exact Finset.mem_image.mpr ⟨(liftAt p z a.1,a.2),Finset.mem_image.mpr ⟨a,ha,rfl⟩,lift⟩
  intro m
  rw [← h.undo] at m
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp m
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  rw [← eq]
  exact in_support hb (down_dom _ _ _ hb) z

lemma translated (h : RateCloud L z X p) {u : Plane} (d : ‖u-z‖ ≤ 12*L) (w : Plane) :
    u + recenter p w ∈ support p (down p X) ↔ u ∈ X.image Prod.fst := by
  rw [← h.supported d,shift_repr]
  constructor
  · intro m
    simpa only [p.shift_neg,← sub_eq_add_neg,sub_add_cancel] using support_shift m (p.index w)
  exact fun m => support_shift m _

end RateCloud
end Orient.Swap.End
