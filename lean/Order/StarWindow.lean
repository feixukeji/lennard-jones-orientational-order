import Order.LiftedMotion
import Order.CrossJetsAffine

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {p : Period} {Y C X : Cloud} {x y : Plane} {l lo hi gap η : ℝ}

def shiftSite (p : Period) (C : Cloud) (u : Map) (x : Plane) :=
  liftMotion p (mobile C u) x

lemma shiftSite_id (p : Period) (C : Cloud) (x : Plane) : shiftSite p C id x = x := by
  have e : mobile C id = id := funext fun x => by simp [mobile]
  rw [shiftSite,e,liftMotion_id]

lemma shiftSite_cont (p : Period) (C : Cloud) (x : Plane) :
    Continuous fun u => shiftSite p C u x := by
  unfold shiftSite liftMotion mobile
  split_ifs <;> fun_prop

lemma shiftSite_near (p : Period) (C : Cloud) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (id : Map), ∀ x, ‖shiftSite p C u x - x‖ < ε := by
  have h : ∀ᶠ u in 𝓝 (id : Map), ∀ y ∈ C.image Prod.fst, ‖u y-y‖ < ε := by
    refine (C.image Prod.fst).eventually_all.mpr fun y _ => ?_
    have c : Continuous (fun u : Map => ‖u y-y‖) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa using hε : ‖id y-y‖ < ε))
  filter_upwards [h] with u hu x
  rw [shiftSite,liftMotion,add_sub_cancel_left,mobile]
  split
  · exact hu _ (by assumption)
  simpa

def neighbours (p : Period) (Y : Cloud) (x : Plane) (l : ℝ) : Finset Plane :=
  (show {z | z ∈ support p Y ∧ ‖z-x‖ ≤ 3*l}.Finite from by
    refine ((p.lift (points Y)).2 (3*l+‖x‖)).subset ?_
    intro z hz
    exact ⟨hz.1,mem_closedBall_zero_iff.mpr
      ((norm_le_norm_sub_add z x).trans (add_le_add hz.2 le_rfl))⟩).toFinset

lemma mem_neighbours : y ∈ neighbours p Y x l ↔ y ∈ support p Y ∧ ‖y-x‖ ≤ 3*l :=
  Set.Finite.mem_toFinset _

lemma neighbours_bound (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → ∀ j, ∀ p : Period, a.radius j ≤ p.L →
      ∀ Y, separated p a.η Y → ∀ x : Plane, ∀ l ∈ Ioc (0:ℝ) (K₀ a),
        (neighbours p Y x l).card ≤ a.R j := by
  have h : ∀ᶠ a in table w, ∀ p : Period, a.η ≤ p.L → ∀ Y, separated p a.η Y →
      ∀ x : Plane, ∀ l ∈ Ioc (0:ℝ) (K₀ a), ((neighbours p Y x l).card:ℝ) ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨K,_,_,_,count⟩ := packing_all (show 0 < η from hη)
    let m := 30*(1+Gen.spacing w.m w.n)
    refine fun _ _ _ _ _ _ => .of_forall fun _ => ?_
    filter_upwards [eventually_ge_atTop (K*(1+(3*m)^2)^2)] with β hb
    intro t ht p hl Y hs x l h
    have lp := h.1
    have lq : l ≤ m := h.2
    refine (count (neighbours p Y x l) id ?_ x (3*m) (by linarith) ?_).trans hb
    · exact fun _ hi _ hk => support_distance hs hl (mem_neighbours.mp hi).1
        (mem_neighbours.mp hk).1
    exact fun _ hz => (mem_neighbours.mp hz).2.trans (by linarith)
  filter_upwards [h,local_scale w] with a b s
  intro n _ j p hp Y hs x l hl
  exact Nat.cast_le (α := ℝ) |>.mp
    ((b p (period_bounds n s hp).2.2.1 Y hs x l hl).trans (radius_ge n j))

def otherSites (p : Period) (Y : Cloud) (x : Plane) (y : Fin 6 → Plane) (l : ℝ) :=
  (neighbours p Y x l).filter fun z => ¬ (z = x ∨ z ∈ range y)

lemma moving_row (hη : 0 < η) (sep : separated p η Y)
    (dom : ∀ a ∈ Y, a.1 ∈ p.domain) (C : Cloud) (hl : 0 < l) (hg : gap < 1.34)
    (hx : x ∈ support p Y) {y : Fin 6 → Plane} (hy : ∀ i, y i ∈ support p Y) :
    ∀ᶠ u in 𝓝 (id : Map),
      let T := shiftSite p C u
      let S := support p (Run.move p (mobile C u) Y)
      Concrete.star S l lo hi gap (T x) (T ∘ y) =
        (∏ i, fall lo hi (err l (T (y i)-T x)) * fall lo hi (err l (T (y (i+1))-T (y i))) *
          rise (1/2) (3/4) (Local.cross (T (y i)-T x) (T (y (i+1))-T x)/l^2)) *
          ∏ z ∈ otherSites p Y x y l, rise gap 1.34 (‖T z-T x‖/l) := by
  filter_upwards [(mobile_limit C).eventually (separation_near hη sep),
    shiftSite_near p C (show 0 < l/2 by positivity)] with u hu small
  intro T S
  let I := neighbours p Y x l
  have sub : ↑I ⊆ support p Y := fun z hz => (mem_neighbours.mp hz).1
  have inj : InjOn T (support p Y) := liftMotion_inj dom hu.1
  have local' (b : Plane) (hb : ‖b-T x‖ ≤ 2*l) : b ∈ S ↔ b ∈ (↑(I.image T) : Set Plane) := by
    rw [show S = T '' support p Y from liftMotion_support dom (mobile C u),Finset.mem_coe,
      Finset.mem_image]
    refine ⟨?_,fun ⟨z,h,e⟩ => ⟨z,sub h,e⟩⟩
    rintro ⟨z,hz,rfl⟩
    refine ⟨z,mem_neighbours.mpr ⟨hz,?_⟩,rfl⟩
    have nz : ‖z-T z‖ < l/2 := by rw [norm_sub_rev]; exact small z
    linarith only [nz,show ‖T x-x‖ < l/2 from small x,hb,
      norm_sub_le_norm_sub_add_norm_sub z (T z) x,norm_sub_le_norm_sub_add_norm_sub (T z) (T x) x]
  rw [star_eq hl hg local',Concrete.star]
  apply congrArg (_ * ·)
  let f := fun z : Plane => if z = T x ∨ z ∈ range (T ∘ y) then (1:ℝ)
    else rise gap 1.34 (‖z-T x‖/l)
  change (∏' z : I.image T, f z) = _
  rw [(I.image T).tprod_subtype f,Finset.prod_image (inj.mono sub),otherSites,Finset.prod_filter]
  refine Finset.prod_congr rfl fun z hz => ?_
  have e : T z = T x ↔ z = x := inj.eq_iff (sub hz) hx
  have m : T z ∈ range (T ∘ y) ↔ z ∈ range y := by
    exact ⟨fun ⟨i,h⟩ => ⟨i,inj (hy _) (sub hz) h⟩,fun ⟨i,h⟩ => ⟨i,congrArg T h⟩⟩
  simp only [f,e,m,ite_not]

end Orient.Swap.Jet
