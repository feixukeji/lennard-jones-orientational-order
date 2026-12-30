import Order.WallCurvature
import Order.PhysicalWall
import Order.PhysicalMetric
import Order.TangentPressure
import Order.ReturnPressure

/-! The wall force is always evaluated at the intrinsic argument.
For a deleted test the force coefficient is the full intrinsic map.
For a retained test it is the difference of the two maps. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q) {m : ℕ}

def wallScore (a : Params) (n : ℕ) (I : Finset (TestIndex b m))
    (D : TestIndex b m → Vec 4) (z : InputVec b) :=
  ∑ i ∈ I, fderiv ℝ (Mod.penalty (Radial.join n)) (G.operator a i z) (D i)

def scoreCost (a : Params) (n : ℕ) (I : Finset (TestIndex b m))
    (D : TestIndex b m → Vec 4) (z : InputVec b) :=
  ∑ i ∈ I, 2*G.strength a n i z * ‖D i‖^2

def wallDelta (A : Frames b) (a : Params) (J : Finset (TestIndex b m))
    (i : TestIndex b m) : InputVec b →L[ℝ] Vec 4 :=
  if i ∈ J then G.operator a i else G.operator a i - G.physicalOp A a i

def wallResponse (A : Frames b) (a : Params) (n : ℕ) (I J : Finset (TestIndex b m))
    (z : InputVec b) :=
  (∑ i ∈ J, G.fee a n i z) -
    G.wallScore a n (I \ J) (fun i => G.wallBase A a i + (G.physicalOp A a i - G.operator a i) z) z

def energyDelta (A : Frames b) (F H : b.Space → ℝ) (z : InputVec b) :=
  F ((flatten b).symm z) - H (axesBack A z)

lemma response_value (A : Frames b) (a : Params) (n : ℕ) {I J : Finset (TestIndex b m)}
    (sub : J ⊆ I) (F H : b.Space → ℝ) (P : MassPath (G.lattice F a n I))
    (t : ℝ) (z : InputVec b) :
    (G.physicalSystem H A a n (I \ J) t (P.tilt t)).defect (P.energy t) z =
      energyDelta A F H z + G.wallResponse A a n I J z := by
  rw [Physical.defect,physicalSystem,MassPath.energy,shifted,massive,lattice]
  dsimp only [massive,Function.comp_apply,innerSL_apply_apply]
  rw [retained_sum (I \ J) (fun i => (G.movingTest A a n i).value z),← sum_sdiff sub]
  simp only [wallResponse,energyDelta,wallScore,MovingWall.value,movingTest,moving,
    sum_add_distrib,fee]
  ring

lemma scoreCost_nn (a : Params) (n : ℕ) (I : Finset (TestIndex b m))
    (D : TestIndex b m → Vec 4) (z : InputVec b) : 0 ≤ G.scoreCost a n I D z :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (G.strength_nn _ _ i z))
    (sq_nonneg _)

end Orient.Vib.Pinned.Net
