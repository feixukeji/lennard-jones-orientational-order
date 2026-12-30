import Order.SpokeChart
import Order.WallEstimate

/-! In a common chart keep only the wall rows supported by its
interior roots. Values of the field outside the chart will not be
charged to the pinned measure. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Mod
open FinVol Cpl

variable {L top : ℕ}

def localRows (a : Params) (n : ℕ) (J : Finset (Idx L top)) (i : Sites L) (z : Vec (dim L)) :=
  ∑ j ∈ incident i top ∩ J, ((2:ℝ)^j.2.1.val)^4 * strength a n j z

lemma localRows_nn (a : Params) (n : ℕ) (J : Finset (Idx L top)) (i : Sites L)
    (z : Vec (dim L)) : 0 ≤ localRows a n J i z :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (strength_nn _ _ j _)

end Orient.Vib.Mod

namespace Orient.Vib.Block.Frame
open Concrete FinVol Cpl

variable {D : Finset Lattice} {L top : ℕ} (p : Frame D L)

def insideWalls (R r : ℝ) (top : ℕ) := (wallSet D R r top).image p.placeWall

def wallRows (a : Params) (n top : ℕ) (R r : ℝ) (X : Field L) (i : Index D) :=
  Mod.localRows a n (p.insideWalls R r top) (p.site i) (Mod.pack L X)

end Orient.Vib.Block.Frame
