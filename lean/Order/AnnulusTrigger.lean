import Order.AnnulusChart
import Orient.Swap.Str.Trigger
import Orient.Evo.Low.Trigger

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

private lemma annulus_good {a : Params} {i : ℕ} {l m θ : ℝ} {S : Set Plane}
    {x : Plane} {f : Fin 6 → Plane} (hl : 0 < l) (hm : 0 < m)
    (tau : a.τ ∈ Set.Ioc (0:ℝ) 1) (ht : a.τ ≤ 1/1000)
    (drift : |m-l| ≤ l*a.τ/100) (mx : x ∈ S) (inj : Function.Injective f)
    (mem : ∀ k, f k ∈ S) (edge : ∀ k, ‖f k-x-basis l θ k‖ ≤ l*a.τ/1000)
    (far : NoExtra l S x f) :
    Good m (a.tol i) S x ∧ ∀ y ∈ S, near m x y → ∃ k, f k = y := by
  have gap : a.τ/10 < a.τ/4 := by linarith only [tau.1]
  have on : Concrete.star S m (a.τ/10) (a.τ/4) 1.3 x f ≠ 0 :=
    (star_perfect hl hm tau drift edge far le_rfl gap).trans_ne one_ne_zero
  have full (y) (hy : y ∈ S) (hy' : near m x y) : ∃ k, f k = y :=
    star_exhaust hm on hy hy'.1 (by linarith only [hy'.2])
  refine ⟨⟨mx,f,inj,fun k => ?_,full,fun k => ?_⟩,full⟩
  · obtain ⟨ne,dist⟩ := star_radii hm gap (by linarith only [ht]) on k
    exact ⟨mem k,ne,by linarith only [dist]⟩
  have tol := gap.le.trans (Evo.Low.tolerance a tau.1 i).1
  have rim := norm_sub_le (f (k+1)-x-basis l θ (k+1)) (f k-x-basis l θ k)
  rw [sub_sub_sub_comm,sub_sub_sub_cancel_right,basis_step] at rim
  have area := (le_div_iff₀ (sq_pos_of_pos hm)).mp
    (star_area hl hm tau drift (edge k) (edge (k+1)))
  exact ⟨(star_error hl hm tau drift (basis_norm hl θ k)
    ((edge k).trans (by linarith only [mul_pos hl tau.1]))).trans tol,
    (star_error hl hm tau drift (basis_norm hl θ (k+2))
      (rim.trans (by linarith only [edge k,edge (k+1)]))).trans tol,
    lt_of_lt_of_le (by positivity) area⟩

theorem annulus_trigger {a : Params} {U : Correction} {j i : ℕ} {p q : Period}
    {ν : Channel} {e : Seam} {v : Lattice} (c : End.Context a U j p q ν)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (ht : a.τ ≤ 1/1000) (ij : i ≤ j)
    (he : e ∈ (run a U).seams j p ν)
    (inj : Set.InjOn (seamField (run a U) j p ν e) ↑(Ring (a.R j)))
    (mid : midRoot (a.R j) v) :
    let r := run a U
    let Y := seamField r j p ν e
    let X := End.sites Y (Ring (a.R j))
    trigger a (r.spacing i) i ↑(X.image Prod.fst) (Y v,∅) = 0 := by
  intro r Y X
  let S : Set Plane := ↑(X.image Prod.fst)
  have hm : 0 < r.spacing i := (spacing_range c.valid c.spaced ij).1
  have mem {w : Lattice} (m : w ∈ Ring (a.R j)) : Y w ∈ S :=
    mem_image.mpr ⟨(Y w,∅),mem_image.mpr ⟨w,m,rfl⟩,rfl⟩
  have suppliedRing {w : Lattice} (m : w ∈ Ring (a.R j)) :
      w ∈ supplied (a.R j) e.oldCore e.periodic :=
    in_supplied (annulus_mem.mp m).1 (annulus_mem.mp m).2
  have site (w : Lattice) (dep : deep (a.R j) w)
      (spokes : ∀ k, w+eu k ∈ Ring (a.R j)) :
      Good (r.spacing i) (a.tol i) S (Y w) ∧
        ∀ y ∈ S, near (r.spacing i) (Y w) y → ∃ k, Y (w+eu k) = y := by
    refine annulus_good (θ := angle (a.R j) p ν) (f := fun k => Y (w+eu k))
      c.pos hm c.test.τ ht (frozen_drift d c.valid c.spaced ij) (mem (deep_mem dep c.Rpos))
      (fun k l eq => Evo.Low.eu_inj (add_left_cancel (inj (spokes k) (spokes l) eq)))
      (fun k => mem (spokes k))
      (fun k => seam_edge c.cold he (deep_mem dep c.Rpos) k (suppliedRing (spokes k))) ?_
    intro y hy ne out
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨t,mt,rfl⟩ := mem_image.mp hb
    by_contra! close
    have dist := supplied_close c.toBandSize c.cold c.test he dep (suppliedRing mt) close
    rcases dist.lt_or_eq with short|unit
    · have eq : t = w := by simp [hex,rad] at short; simp [Prod.ext_iff]; omega
      exact ne (congrArg Y eq)
    obtain ⟨k,eq⟩ := Rigid.hex_one.mp unit
    exact out ⟨k,congrArg Y (sub_eq_iff_eq_add'.mp eq).symm⟩
  have inside {w : Lattice} (hw : hex w ≤ 2) : deep (a.R j) (v+w) := by
    have one : 1 ≤ a.scale j := one_le_pow₀ (by decide)
    exact deep_mid c.toBandSize mid (by omega)
  have root : deep (a.R j) v := by simpa using inside (w := 0) (by simp [hex,rad])
  have unit (k : Fin 6) : hex (eu k) = 1 := Rigid.hex_one.mpr ⟨k,rfl⟩
  have first (k : Fin 6) := inside ((unit k).le.trans (by decide : 1 ≤ 2))
  obtain ⟨good,full⟩ := site v root (fun k => deep_mem (first k) c.Rpos)
  refine trigger_off hm ⟨c.test.τ.1,by linarith only [ht]⟩ good ?_
  intro y hy ny
  obtain ⟨k,rfl⟩ := full y hy ny
  refine (site _ (first k) (fun l => ?_)).1
  rw [add_assoc]
  exact deep_mem (inside (hex_edge (unit k).le l)) c.Rpos

end Orient.Swap.Str
