import Order.JetMotion
import Orient.Swap.Loc.Recognition

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

def liftMotion (p : Period) (u : Map) (x : Plane) := x+(u (p.wrap x)-p.wrap x)

lemma liftMotion_id (p : Period) (x : Plane) : liftMotion p id x = x := by
  simp [liftMotion]

lemma liftMotion_shift (p : Period) (u : Map) (x : Plane) (b : Lattice) :
    liftMotion p u (x+p.shift b) = liftMotion p u x+p.shift b := by
  rw [liftMotion,liftMotion,wrap_periodic]
  abel

lemma liftMotion_apply {p : Period} {x : Plane} (hx : x ∈ p.domain) (u : Map) :
    liftMotion p u x = u x := by rw [liftMotion,wrap_id hx,add_sub_cancel]

lemma liftMotion_wrap (p : Period) (u : Map) (x : Plane) :
    p.wrap (liftMotion p u x) = p.wrap (u (p.wrap x)) := by
  obtain ⟨w,h⟩ := wrap_lift p x
  conv_lhs => arg 2; arg 3; rw [h]
  rw [liftMotion_shift,liftMotion_apply (wrap_mem p x),wrap_periodic]

lemma liftMotion_cont (p : Period) (x : Plane) : Continuous fun u => liftMotion p u x := by
  unfold liftMotion
  fun_prop

lemma support_wrap {p : Period} {Y : Cloud} (dom : ∀ x ∈ Y, x.1 ∈ p.domain) (x : Plane) :
    x ∈ support p Y ↔ p.wrap x ∈ Y.image Prod.fst := by
  constructor
  · intro h
    obtain ⟨y,hy,v,rfl⟩ := mem_iUnion₂.mp h
    obtain ⟨a,ha,rfl⟩ := hy.1
    dsimp only
    rw [add_comm,wrap_periodic,wrap_id (dom _ ha)]
    exact Finset.mem_image_of_mem _ ha
  intro m
  obtain ⟨a,ha,e⟩ := Finset.mem_image.mp m
  obtain ⟨w,hw⟩ := wrap_lift p x
  exact mem_iUnion₂.mpr ⟨a.1,⟨⟨a,ha,rfl⟩,dom a ha⟩,w,by dsimp only; rw [e,add_comm,← hw]⟩

lemma liftMotion_inj {p : Period} {Y : Cloud} {u : Map}
    (dom : ∀ x ∈ Y, x.1 ∈ p.domain) (h : Ready p Y u) :
    InjOn (liftMotion p u) (support p Y) := by
  intro x hx y hy eq
  have e := congrArg p.wrap eq
  rw [liftMotion_wrap,liftMotion_wrap] at e
  have same := h ((support_wrap dom _).mp hx) ((support_wrap dom _).mp hy) e
  rw [liftMotion,liftMotion,same] at eq
  exact add_right_cancel eq

lemma liftMotion_support {p : Period} {Y : Cloud} (dom : ∀ x ∈ Y, x.1 ∈ p.domain) (u : Map) :
    support p (Run.move p u Y) = liftMotion p u '' support p Y := by
  have md : ∀ x ∈ Run.move p u Y, x.1 ∈ p.domain := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
    exact wrap_mem ..
  ext x
  rw [support_wrap md]
  constructor
  · intro m
    obtain ⟨_,h,e⟩ := Finset.mem_image.mp m
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    change p.wrap (u y.1) = p.wrap x at e
    obtain ⟨b,hb⟩ := wrap_lift p x
    obtain ⟨c,hc⟩ := wrap_lift p (u y.1)
    refine ⟨y.1+p.shift (b-c),(support_wrap dom _).mpr ?_,?_⟩
    · rw [wrap_periodic,wrap_id (dom _ hy)]
      exact Finset.mem_image_of_mem _ hy
    rw [liftMotion_shift,liftMotion_apply (dom _ hy),shift_sub,hc,e]
    exact (show p.wrap x+p.shift c+(p.shift b-p.shift c) = p.wrap x+p.shift b by abel).trans hb.symm
  rintro ⟨y,hy,rfl⟩
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp ((support_wrap dom _).mp hy)
  rw [liftMotion_wrap,← eq]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ ha,rfl⟩

end Orient.Swap.Jet
