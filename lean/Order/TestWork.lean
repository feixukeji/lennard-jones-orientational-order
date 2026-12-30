import Order.WallRead
import Order.FrameBudget
import Order.ShortForce

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {D : Finset Lattice} {M N top : ℕ} {a : Params} {U : Correction}
    {x c C t r : ℝ}

def difference (p : Frame D M) (q : Frame D N) (z : Sample (Mod.dim M) (Mod.dim N)) :
    Patch := fun v => (Mod.pack M).symm z.1 (p.atSite v) - (Mod.pack N).symm z.2 (q.atSite v)

def tested {D : Finset Lattice} (ζ : Lattice → ℝ) (P : Patch) (g : Index D → ℝ) :=
  ∑ j, cutoff D ζ j ^ 2 * (components D P j * g j)

namespace Frame
variable (p : Frame D M)

def testField (ζ : Lattice → ℝ) (P : Patch) := p.lift ζ • p.lift ζ • p.extend P

def wallWork (a : Params) (top n : ℕ) (r : ℝ) (ζ : Lattice → ℝ) (P : Patch)
    (z : Vec (Mod.dim M)) :=
  Mod.wallDrive a n (Mod.nearWalls M top r) z (Mod.pack M (p.testField ζ P))

def readForce (a : Params) (U : Correction) (x t : ℝ) (top n : ℕ)
    (z : Vec (Mod.dim M)) (j : Index D) :=
  fderiv ℝ (Mod.potential a U top x n t 0) z (Mod.pack M (p.basis j))

def value (z : Vec (Mod.dim M)) (j : Index D) := ⟪Mod.pack M (p.basis j),z⟫

lemma value_eq (z : Vec (Mod.dim M)) (j : Index D) :
    p.value z j = (Mod.pack M).symm z (p.site j) (slot D j).2 := by
  obtain ⟨w,rfl⟩ := (Mod.pack M).surjective z
  rw [value,ContinuousLinearEquiv.symm_apply_apply,Mod.pack_inner,
    sum_eq_single_of_mem (p.site j) (mem_univ _)]
  · simp [basis,Mod.atom,unitPlane,EuclideanSpace.inner_single_left]
  intro i _ ne
  simp [basis,Mod.atom,ne]

lemma wall_sum (a : Params) (top n : ℕ) (r : ℝ) (ζ : Lattice → ℝ) (P : Patch)
    (z : Vec (Mod.dim M)) :
    tested ζ P (fun j =>
      Mod.wallDrive a n (Mod.nearWalls M top r) z (Mod.pack M (p.basis j))) =
      p.wallWork a top n r ζ P z := by
  unfold tested wallWork Mod.wallDrive
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact p.sum_test ζ (components D P)
    ((fderiv ℝ (Mod.fee n (Mod.wallOp a j)) z).comp (Mod.pack M).toContinuousLinearMap)

theorem test_split (v : Mod.Valid a U x c C M) (top n : ℕ) (hr : r ≤ (M:ℝ)/4)
    (ζ : Lattice → ℝ) (P : Patch) (z : Vec (Mod.dim M)) :
    tested ζ P (p.readForce a U x t top n z) =
      fderiv ℝ (Mod.nearEnergy a U x r (Mod.shortLevels a M r)) ((Mod.pack M).symm z)
        (p.testField ζ P) + p.wallWork a top n r ζ P z +
      2*t*tested ζ P (p.value z) + tested ζ P (p.remainderForce a U x top n r z) := by
  rw [← p.wall_sum]
  let F := fderiv ℝ (Mod.nearEnergy a U x r (Mod.shortLevels a M r)) ((Mod.pack M).symm z)
  change _ = F (p.lift ζ • p.lift ζ • p.vector (components D P)) + _ + _ + _
  rw [← p.sum_test]
  simp only [tested,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e := Mod.split_force (t := t) v top n hr (p.site j) (unitPlane (slot D j).2) z
  simp only [readForce,basis,remainderForce,value,F,e]
  ring

lemma expand_test (ζ : Lattice → ℝ) (P : Patch) (j : Mod.Idx M top) (a : Params) :
    Mod.argument a j (p.testField ζ P) =
      ∑ i, (cutoff D ζ i ^ 2 * components D P i) • Mod.argument a j (p.basis i) := by
  change Mod.argument a j (p.lift ζ • p.lift ζ • p.vector (components D P)) = _
  rw [← p.vec_test]
  simp only [vector,map_sum,map_smul]

end Frame
end Orient.Vib.Block
