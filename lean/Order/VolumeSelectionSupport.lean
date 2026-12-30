import Order.VolumeCompletionGeometry
import Order.VolumeCompletionAxes
import Order.VolumeFit
import Order.FlowLocalBase

/-! Read stars and triggers on the plane cloud. Only points in the
interior of the common disc use this description of the periodic support. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.Selection
open Concrete Swap.End

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z t : Plane}
  {X : Cloud} {e : Plane ≃ᵢ Plane} {b : Bool}

def pointsOf (X : Cloud) : Set Plane := ↑(X.image Prod.fst)

lemma points_image (e : Plane ≃ᵢ Plane) (X : Cloud) :
    pointsOf (act e X) = e '' pointsOf X := by
  ext u
  obtain ⟨v,rfl⟩ := e.surjective u
  exact (act_sites e X v).trans (e.injective.mem_set_image ..).symm

lemma norm_image (e : Plane ≃ᵢ Plane) (x y : Plane) : ‖e x-e y‖ = ‖x-y‖ := by
  rw [← dist_eq_norm,e.dist_eq,dist_eq_norm]

lemma room (d : FlowLocal.Data a U j p) :
    2*(run a U).spacing j + 35*K₀ a*a.R j ≤ 3*p.L/10 := by
  have le := (Swap.reach_ge (d.one j) (Swap.spacing_range d.valid d.spaced le_rfl)).2
  linarith only [le,d.long,d.size.pos]

lemma site_star (d : FlowLocal.Data a U j p) (hp : Placed p z X)
    (near : ‖t-z‖ ≤ 35*K₀ a*a.R j) (lo hi : ℝ) (f : Fin 6 → Plane) :
    Concrete.star (Concrete.support p (down p X)) ((run a U).spacing j) lo hi 1.3 t f =
      Concrete.star (pointsOf X) ((run a U).spacing j) lo hi 1.3 t f := by
  refine Swap.star_eq d.size.pos (by norm_num) (fun y hy => hp.supported ?_) f
  exact (norm_sub_le_norm_sub_add_norm_sub y t z).trans ((add_le_add hy near).trans (room d))

lemma site_trigger (d : FlowLocal.Data a U j p) (hp : Placed p z X)
    {x : Plane × Bits} (near : ‖x.1-z‖ ≤ 35*K₀ a*a.R j) :
    trigger a ((run a U).spacing j) j (Concrete.support p (down p X)) (Swap.End.rep p x) =
      trigger a ((run a U).spacing j) j (pointsOf X) x := by
  refine shifted_trigger d.size.pos d.size.τ ?_ x.2
  intro u hu
  rw [support_at_wrap]
  apply hp.supported
  rw [add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add hu near).trans (room d))

def clients (a : Params) (j : ℕ) (l : ℝ) (p : Period) (z t : Plane) (X : Cloud) :=
  ∏ x ∈ down p X, (1-cap (a.cz*a.R j) ‖liftAt p z x.1-t‖ *
    trigger a l j (Concrete.support p (down p X)) x)

lemma clients_image (d : FlowLocal.Data a U j p) (d' : FlowLocal.Data a U j q)
    (hp : Placed p z X) (hq : Placed q (e z) (act e X))
    (offset : ‖z-t‖ ≤ 2*a.R j) :
    clients a j ((run a U).spacing j) q (e z) (e t) (act e X) =
      clients a j ((run a U).spacing j) p z t X := by
  let l := (run a U).spacing j
  rw [clients,clients,down_rep,down_rep,Finset.prod_image hq.injective,Finset.prod_image hp.injective]
  change (∏ y ∈ X.image (imagePoint e), _) = _
  rw [Finset.prod_image (imagePoint_injective e).injOn]
  refine Finset.prod_congr rfl fun x hx => ?_
  change 1-cap (a.cz*a.R j) ‖liftAt q (e z) (q.wrap (e x.1))-e t‖ *
      trigger a l j (Concrete.support q (down q (act e X))) (Swap.End.rep q (imagePoint e x)) =
    1-cap (a.cz*a.R j) ‖liftAt p z (p.wrap x.1)-t‖ *
      trigger a l j (Concrete.support p (down p X)) (Swap.End.rep p x)
  have lift : liftAt q (e z) (q.wrap (e x.1)) = e x.1 := hq.lift (act_mem e hx)
  rw [lift,hp.lift hx,norm_image]
  by_cases off : cap (a.cz*a.R j) ‖x.1-t‖ = 0
  · rw [off,zero_mul,zero_mul]
  have near : ‖x.1-z‖ ≤ 35*K₀ a*a.R j := by
    have pos := d.size.τ.cz.1
    have r := d.pos
    have bound := Swap.cap_support (by positivity) off
    rw [norm_sub_rev] at offset
    have k := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (a.R j)) (Swap.K_large a)
    have c := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (a.R j)) d.size.τ.cz.2
    linarith only [bound,offset,k,c,norm_sub_le_norm_sub_add_norm_sub x.1 t z,norm_nonneg (x.1-z)]
  have near' : ‖(imagePoint e x).1-e z‖ ≤ 35*K₀ a*a.R j := (norm_image e _ _).trans_le near
  rw [site_trigger d' hq near',site_trigger d hp near,points_image]
  exact congrArg (fun u => 1-cap (a.cz*a.R j) ‖x.1-t‖ * u) (trigger_image e a l j (pointsOf X) x)

end Orient.Evo.Volume.Selection
