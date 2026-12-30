import Order.StarJets
import Order.TriggerShift
import Orient.Rec.Fibre.Spokes
import Orient.Swap.Str.Trigger
import Orient.Swap.Loc.Orbit

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete Rec.Fibre

variable {x : Plane} {S : Set Plane} {l lo hi : ℝ} {y : Fin 6 → Plane}

private lemma good_spokes (hl : 0 < l) (lt : lo < hi) (tiny : hi ≤ 1/500)
    (h : Concrete.star S l lo hi 1.31 x y ≠ 0) : Spokes l x y 0.003 := by
  refine spokes_of_err hl (by norm_num : (0:ℝ) ≤ 1/500) le_rfl fun i => ?_
  have g := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h) i (Finset.mem_univ _)
  exact ⟨(fall_lt lt (left_ne_zero_of_mul (left_ne_zero_of_mul g))).le.trans tiny,
    (fall_lt lt (right_ne_zero_of_mul (left_ne_zero_of_mul g))).le.trans tiny,
    (Str.star_fan hl lt (by linarith) h i).2.2⟩

private lemma exhausted (hl : 0 < l) (h : Concrete.star S l lo hi 1.31 x y ≠ 0)
    {z : Plane} (m : z ∈ S) (ne : z ≠ x) (near : ‖z-x‖ ≤ 1.31*l) : ∃ i, y i = z := by
  by_contra no
  apply right_ne_zero_of_mul h
  apply tprod_of_exists_eq_zero
  refine ⟨⟨z,m⟩,?_⟩
  rw [ite_eq_right (show ¬(z = x ∨ z ∈ range y) from not_or.mpr ⟨ne,no⟩)]
  exact step_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_iff₀ hl).mpr near)) (by norm_num))

-- A candidate only needs the coarse spoke bounds, even if its own star
-- vanishes. Every nonzero summand must lie in its six-element orbit.
private lemma orbit_sum (hl : 0 < l) (lt : lo < hi) (tiny : hi ≤ 1/500)
    (v : Str.Spokes S x) (hv : Spokes l x v.val 0.01) :
    (∑' y : Str.Spokes S x, Concrete.star S l lo hi 1.31 x y.val) =
      6 * Concrete.star S l lo hi 1.31 x v.val := by
  let rot (k : Fin 6) : Str.Spokes S x := ⟨fun i => v.val (k+i),
    fun _ _ e => add_left_cancel (v.property.1 e),fun i => v.property.2 _⟩
  have inj : Function.Injective rot := by
    intro i k e
    have a : v.val (i+0) = v.val (k+0) := congrArg (fun y : Str.Spokes S x => y.val 0) e
    simpa using v.property.1 a
  rw [tsum_eq_sum (s := Finset.univ.image rot),Finset.sum_image inj.injOn]
  · have eq (k) : Concrete.star S l lo hi 1.31 x (rot k).val =
        Concrete.star S l lo hi 1.31 x v.val := star_rotate v.val k ..
    simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  intro y out
  by_contra h
  have sub (i) : ∃ j, y.val j = v.val i :=
    exhausted hl h (v.property.2 i).1 (v.property.2 i).2
      (by linarith only [hl,(abs_le.mp (hv.length i)).2])
  obtain ⟨k,hk⟩ := sub 0
  have hy := (good_spokes hl lt tiny h).weaken hl
  have gy : Spokes l x (fun i => y.val (k+i)) 0.01 :=
    ⟨fun i => hy.length _,fun i => by rw [← add_assoc]; exact hy.step _⟩
  have eq := hv.agree gy hl (fun i => by
    obtain ⟨j,hj⟩ := sub i
    exact ⟨j-k,by simpa using hj⟩) 0 (by simpa using hk.symm)
  refine out (Finset.mem_image.mpr ⟨-k,Finset.mem_univ _,Subtype.ext (funext fun i => ?_)⟩)
  change v.val (-k+i) = y.val i
  rw [eq,add_neg_cancel_left]

private lemma transfer_spokes {x' : Plane} {v : Fin 6 → Plane} (hl : 0 < l)
    (h : Spokes l x y 0.003) (dx : ‖x'-x‖ ≤ l/1000)
    (dy : ∀ i, ‖v i-y i‖ ≤ l/1000) : Spokes l x' v 0.01 := by
  have e (i) : ‖(v i-x')-(y i-x)‖ ≤ 2*(l/1000) := by
    rw [sub_sub_sub_comm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (dy i) dx)
  constructor
  · intro i
    have d := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (e i))
    have t := abs_le.mp (h.length i)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro i
  have a := norm_sub_le_norm_sub_add_norm_sub (v (i+1)-x') (y (i+1)-x) (rot6 (v i-x'))
  have b := norm_sub_le_norm_sub_add_norm_sub (y (i+1)-x) (rot6 (y i-x)) (rot6 (v i-x'))
  rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev (y i-x)] at b
  linarith only [hl,a,b,h.step i,e i,e (i+1)]

def row (S : Set Plane) (x : Plane) (l lo hi : ℝ) :=
  (∑' y : Str.Spokes S x, Concrete.star S l lo hi 1.31 x y.val)/6

lemma moving_orbit {p : Period} {Y : Cloud} {η : ℝ} (hp : 0 < η)
    (sep : separated p η Y) (dom : ∀ i ∈ Y, i.1 ∈ p.domain)
    (hx : x ∈ support p Y) (hl : 0 < l) (lt : lo < hi) (tiny : hi ≤ 1/500) (M : Cloud) :
    let S := fun u => support p (Run.move p (mobile M u) Y)
    let T := shiftSite p M
    let W := fun u => row (S u) (T u x) l lo hi
    W =ᶠ[𝓝 (id : Map)] (fun _ => 0) ∨
      ∃ y : Fin 6 → Plane, (∀ i, y i ∈ support p Y) ∧
        W =ᶠ[𝓝 (id : Map)] starMotion p Y M l lo hi 1.31 x y := by
  intro S T W
  have near : ∀ᶠ u in 𝓝 (id : Map), InjOn (T u) (support p Y) ∧
      ∀ z, ‖T u z-z‖ < l/2000 := by
    filter_upwards [(mobile_limit M).eventually (separation_near hp sep),
      shiftSite_near p M (show 0 < l/2000 by positivity)] with u h s
    exact ⟨liftMotion_inj dom h.1,s⟩
  have image (u) : S u = T u '' support p Y := liftMotion_support dom _
  by_cases yes : ∃ u : Map, (∀ z, ‖T u z-z‖ < l/2000) ∧
      ∃ y : Str.Spokes (S u) (T u x), Concrete.star (S u) l lo hi 1.31 (T u x) y.val ≠ 0
  · right
    obtain ⟨u,small,y,pos⟩ := yes
    have hit (i) : ∃ z ∈ support p Y, T u z = y.val i := by
      change y.val i ∈ T u '' support p Y
      rw [← image]
      exact (y.property.2 i).1
    choose v mv eq using hit
    have inj : Function.Injective v := fun i j h =>
      y.property.1 ((eq i).symm.trans ((congrArg (T u) h).trans (eq j)))
    have ne (i) : v i ≠ x := fun h => (y.property.2 i).2 ((eq i).symm.trans (congrArg (T u) h))
    refine ⟨v,mv,?_⟩
    filter_upwards [near] with w hw
    let b : Str.Spokes (S w) (T w x) := ⟨T w ∘ v,fun i j e => inj (hw.1 (mv i) (mv j) e),
      fun i => ⟨(image w).symm ▸ Set.mem_image_of_mem (T w) (mv i),
        fun e => ne i (hw.1 (mv i) hx e)⟩⟩
    have close (z) : ‖T w z - T u z‖ ≤ l/1000 := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
      rw [norm_sub_rev z]
      linarith only [small z,hw.2 z]
    have hb : Spokes l (T w x) b.val 0.01 :=
      transfer_spokes hl (good_spokes hl lt tiny pos) (close x)
        (fun i => by rw [← eq i]; exact close (v i))
    change row (S w) (T w x) l lo hi = Concrete.star (S w) l lo hi 1.31 (T w x) b.val
    rw [row,orbit_sum hl lt tiny b hb]
    ring
  left
  filter_upwards [near] with u hu
  change row (S u) (T u x) l lo hi = 0
  have off (y : Str.Spokes (S u) (T u x)) :
      Concrete.star (S u) l lo hi 1.31 (T u x) y.val = 0 :=
    by_contra fun h => yes ⟨u,hu.2,y,h⟩
  simp only [row,off,tsum_zero,zero_div]

end Orient.Swap.Jet.OldTest
