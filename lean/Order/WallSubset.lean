import Order.FrameTest
import Order.FrameSize

noncomputable section
open LJ hiding box
open Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol

abbrev WallCode (top : ℕ) := Σ k : Fin (top+1), Mod.Test k.val

def wallSet (D : Finset Lattice) (R r : ℝ) (top : ℕ) :=
  interior D R ×ˢ (univ.filter fun j : WallCode top => (2:ℝ)^j.1.val < r)

namespace Frame

variable {D : Finset Lattice} {M top : ℕ} {R r : ℝ}

def placeWall (p : Frame D M) (j : Lattice × WallCode top) : Mod.Idx M top :=
  (p.atSite j.1,j.2)

theorem wall_inj (p : Frame D M) :
    Set.InjOn (p.placeWall (top := top)) ↑(wallSet D R r top) := by
  intro j hj k hk eq
  obtain ⟨site, code⟩ := Prod.mk.inj eq
  exact Prod.ext (p.inj_inner (mem_product.mp hj).1 (mem_product.mp hk).1 site) code

theorem wall_restrict (p : Frame D M) {ζ : Lattice → ℝ}
    (h : Protected D R ζ) (hs : 4*r ≤ R)
    (a : Params) (top n : ℕ) (z : Vec (Mod.dim M)) {T : Field M} (ht : p.Supported ζ T) :
    Mod.wallDrive a n (Mod.nearWalls M top r) z (Mod.pack M T) =
      ∑ j ∈ wallSet D R r top,
        fderiv ℝ (Mod.penalty (Radial.join n)) (Mod.wallOp a (p.placeWall j) z)
          (Mod.argument a (p.placeWall j) T) := by
  let G (j : Mod.Idx M top) :=
    fderiv ℝ (Mod.penalty (Radial.join n)) (Mod.wallOp a j z) (Mod.argument a j T)
  have sub : (wallSet D R r top).image p.placeWall ⊆ Mod.nearWalls M top r := by
    refine image_subset_iff.mpr fun j hj => ?_
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_product.mp hj).2).2⟩
  calc
    _ = ∑ j ∈ Mod.nearWalls M top r, G j := by
      unfold Mod.wallDrive
      refine sum_congr rfl fun j _ => ?_
      have d := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).differentiable (by norm_num)
      have chain := (d _).hasFDerivAt.comp z (Mod.wallOp a j).hasFDerivAt
      rw [show fderiv ℝ (Mod.fee n (Mod.wallOp a j)) z = _ from chain.fderiv]
      change fderiv ℝ (Mod.penalty (Radial.join n)) (Mod.wallOp a j z)
        (Mod.argument a j ((Mod.pack M).symm (Mod.pack M T))) = G j
      rw [ContinuousLinearEquiv.symm_apply_apply]
    _ = ∑ j ∈ (wallSet D R r top).image p.placeWall, G j := by
      refine (sum_subset sub ?_).symm
      intro j hj out
      have near : (2:ℝ)^j.2.1.val < r := (mem_filter.mp hj).2
      have miss : j.1 ∉ (interior D R).image p.atSite := by
        intro m
        obtain ⟨v, hv, eq⟩ := mem_image.mp m
        exact out (mem_image.mpr ⟨(v, j.2), mem_product.mpr
          ⟨hv, mem_filter.mpr ⟨mem_univ _, near⟩⟩, Prod.ext eq rfl⟩)
      have agree (v) (hv : v ∈ Concrete.box (4*2^j.2.1.val)) :
          periodic T j.1 v = periodic (0 : Field M) j.1 v := by
        rw [p.misses h ht miss ((box_distance hv).trans (by linarith only [near, hs])),
          reindex p.pos]
        rfl
      have zero : Mod.argument a j T = 0 := by
        rw [← map_zero (Mod.argument a j)]
        unfold Mod.argument Mod.wallMap
        rw [smul_apply, smul_apply]
        exact congrArg (fun y => _ • Mod.four y) (Mod.tests_congr (List.get_mem _ j.2.2) agree)
      unfold G
      rw [zero, map_zero]
    _ = _ := sum_image p.wall_inj

end Frame
end Orient.Vib.Block
