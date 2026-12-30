import Order.AnnulusTrigger
import Order.RateCloud
import Order.RateShift

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem wrapped_trigger {a : Params} {U : Correction} {j i : ℕ} {p q : Period}
    {ν : Channel} {e : Seam} {v : Lattice} (c : End.Context a U j p q ν)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (ht : a.τ ≤ 1/1000) (ij : i < j)
    (scale : 4*reach a i ≤ End.width a j)
    (he : e ∈ (run a U).seams j p ν)
    (inj : Set.InjOn (seamField (run a U) j p ν e) ↑(Ring (a.R j)))
    (mid : midRoot (a.R j) v)
    (cloud : End.RateCloud (End.length (run a U) j) (centre (a.R j) p ν)
      (End.sites (seamField (run a U) j p ν e) (Ring (a.R j))) p) :
    let r := run a U
    let Y := seamField r j p ν e
    let X := End.sites Y (Ring (a.R j))
    trigger a (r.spacing i) i (support p (End.down p X)) (p.wrap (Y v),∅) = 0 := by
  intro r Y X
  have hl := spacing_range c.valid c.spaced ij.le
  have one : 1 ≤ (a.R i:ℝ) := by linarith only [c.num.big,c.num.cold,radius_ge c.num i]
  have room : 2*r.spacing i ≤ End.length r j := by
    have le := (reach_ge one hl).2
    unfold reach at scale
    linarith only [le,hl.1,scale,c.bounds.2]
  have mv : v ∈ Ring (a.R j) := annulus_mem.mpr (by unfold midRoot at mid; omega)
  have mem : (Y v,∅) ∈ X := mem_image.mpr ⟨v,mv,rfl⟩
  have view : End.nearView (support p (End.down p X)) ↑(X.image Prod.fst)
      (p.wrap (Y v)) (Y v) (2*r.spacing i) :=
    fun _ hu => cloud.trigger_view mem (hu.trans room)
  exact (End.shifted_trigger hl.1 c.test view ∅).trans (annulus_trigger c d ht ij.le he inj mid)

end Orient.Swap.Str
