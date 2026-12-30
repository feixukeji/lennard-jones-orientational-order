import Order.SpokeSymmetry
import Order.TurnAlgebra

/-! Rotations and reflections of a lattice frame. -/
noncomputable section
open LJ LJ.Local Real
open scoped Classical RealInnerProductSpace
namespace Orient.Vib
open Concrete

def symmetry (a : Fin 6) (b : Bool) := (spoke_symmetry a b).choose
def indexDir (a : Fin 6) (b : Bool) (k : Fin 6) := if b then a-k else a+k
def signed (b : Bool) (x : ℝ) := if b then -x else x

theorem symmetry_index (a : Fin 6) (b : Bool) (v : Lattice) :
    (symmetry a b).σ v = turn a b v := (spoke_symmetry a b).choose_spec.1 _

theorem symmetry_eu (a : Fin 6) (b : Bool) (k : Fin 6) :
    (symmetry a b).Q (pt (eu k)) = pt (eu (indexDir a b k)) :=
  (spoke_symmetry a b).choose_spec.2 _

theorem symmetry_normal (a : Fin 6) (b : Bool) (x : Plane) :
    (symmetry a b).Q (rotJ x) = (signed b 1) • rotJ ((symmetry a b).Q x) := by
  let d := pt (eu 0)
  have next (k : Fin 6) : pt (eu (k+1)) =
      (1/2 : ℝ) • pt (eu k) + (√3/2) • rotJ (pt (eu k)) :=
    (Rigid.unit_next k).trans (expand_six _)
  have base : (symmetry a b).Q (rotJ d) = signed b 1 • rotJ ((symmetry a b).Q d) := by
    have e := symmetry_eu a b (0+1)
    rw [next, map_add, map_smul, map_smul] at e
    have step : pt (eu (indexDir a b (0+1))) =
        (1/2 : ℝ) • (symmetry a b).Q d +
          (√3/2) • (signed b 1 • rotJ ((symmetry a b).Q d)) := by
      unfold d
      rw [symmetry_eu]
      cases b
      · simpa [indexDir, signed] using next a
      · simpa [indexDir, signed, sub_eq_add_neg] using retreat_six a
    exact smul_right_injective Plane (by positivity : √3/2 ≠ 0) (add_left_cancel (e.trans step))
  have twice (v : Plane) : rotJ (rotJ v) = -v := by
    apply plane_ext <;> simp [rotJ_apply0, rotJ_apply1]
  rw [unit_expand d x (Rigid.unit_norm 0)]
  simp only [map_add, map_smul, twice, map_neg, base]
  cases b <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> module

theorem symmetry_rot (a : Fin 6) (b : Bool) (t : ℝ) (x : Plane) :
    (symmetry a b).Q (rotP (signed b t) x) = rotP t ((symmetry a b).Q x) := by
  rw [expand_turn, expand_turn, map_add, map_smul, map_smul, symmetry_normal]
  cases b <;> simp [signed]

end Orient.Vib
