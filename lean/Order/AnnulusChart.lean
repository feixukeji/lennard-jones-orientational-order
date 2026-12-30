import Order.AnnulusSites
import Orient.Swap.Loc.Band

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem annulus_chart {a : Params} {U : Correction} {j k : ℕ} {p : Period} {ν : Channel}
    {e : Seam} {v : Lattice} (size' : BandSize a j ((run a U).spacing j)) (cold : a.Cold)
    (ts : TestScale a) (valid : a.Valid) (d : a.c ∈ Set.Ioc (0:ℝ) (1/100))
    (sp : (run a U).Spaced j) (he : e ∈ (run a U).seams j p ν)
    (inj : Set.InjOn (seamField (run a U) j p ν e) ↑(Ring (a.R j)))
    (mid : midRoot (a.R j) v) (hk : k ≤ a.topBit j) :
    let r := run a U
    let Y := seamField r j p ν e
    let X := End.sites Y (Ring (a.R j))
    FullPatch a (r.spacing (birth a k)) (2^k) ↑(X.image Prod.fst) (Y v) (fun w => Y (v+w)) := by
  intro r Y X
  have scale : 2^k ≤ a.scale j := Nat.pow_le_pow_right (by decide) hk
  have room : 16*2^(k+1) ≤ a.R j := by
    rw [pow_succ]
    have := size'.active
    omega
  have inc {w : Lattice} (hw : hex w ≤ 4*2^k+1) : v+w ∈ Ring (a.R j) := by
    refine annulus_mem.mpr (mid_inside mid room ?_)
    rw [pow_succ]
    have : 1 ≤ 2^k := one_le_pow₀ (by decide)
    omega
  have suppliedRing {w : Lattice} (m : w ∈ Ring (a.R j)) :
      w ∈ supplied (a.R j) e.oldCore e.periodic :=
    in_supplied (annulus_mem.mp m).1 (annulus_mem.mp m).2
  refine ⟨by simp,?_,?_,?_⟩
  · intro w hw t ht eq
    exact add_left_cancel (inj (inc (ball_mem.mp hw)) (inc (ball_mem.mp ht)) eq)
  · intro w hw
    exact mem_image.mpr ⟨(Y (v+w),∅),mem_image.mpr ⟨v+w,inc (ball_mem.mp hw),rfl⟩,rfl⟩
  intro w hw
  have born : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  have deep := deep_mid size' mid (hw.trans (Nat.mul_le_mul_left 4 scale))
  have hr : 0 < a.R j := by have := size'.big; omega
  refine star_perfect (θ := angle (a.R j) p ν) size'.pos (spacing_range valid sp born).1
    ts.τ (frozen_drift d valid sp born) ?_ ?_ (by linarith only [ts.τ.1]) (by linarith only [ts.τ.1])
  · intro i
    rw [← add_assoc]
    exact seam_edge cold he (deep_mem deep hr) i
      (by rw [add_assoc]; exact suppliedRing (inc (hex_edge hw i)))
  intro y hy ne out
  obtain ⟨a',ha',rfl⟩ := mem_image.mp hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha'
  by_contra! near
  have dist := supplied_close size' cold ts he deep (suppliedRing ht) near
  rcases dist.lt_or_eq with short|unit
  · have eq : t = v+w := by
      simp [hex,rad] at short
      simp [Prod.ext_iff]
      omega
    exact ne (congrArg Y eq)
  obtain ⟨i,eq⟩ := Rigid.hex_one.mp unit
  exact out ⟨i,congrArg Y ((add_assoc v w (eu i)).symm.trans (sub_eq_iff_eq_add'.mp eq).symm)⟩

end Orient.Swap.Str
