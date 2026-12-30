import Orient.Vib.Gra.Coefficient
import Orient.Rec.Fibre.FaceError

/-! Cartesian coordinates relative to a directed unit vector. -/
noncomputable section
open LJ LJ.Local Real
open scoped RealInnerProductSpace
namespace Orient.Vib
open Concrete

lemma unit_expand (a x : Plane) (ha : ‖a‖ = 1) :
    x = ⟪a,x⟫ • a + Local.cross a x • rotJ a := by
  have e : (a 0)^2+(a 1)^2 = 1 := by rw [← norm_sq_coord,ha,one_pow]
  apply plane_ext <;>
    simp only [inner_coord,Local.cross,rotJ_apply0,rotJ_apply1,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  · linear_combination -(x 0) * e
  · linear_combination -(x 1) * e

lemma expand_turn (a : ℝ) (x : Plane) :
    rotP a x = cos a • x + sin a • rotJ x := by
  apply plane_ext <;> simp [rotP_apply0,rotP_apply1,rotJ_apply0,rotJ_apply1] <;> ring

lemma expand_six (x : Plane) :
    rot6 x = (1/2:ℝ) • x + (√3/2) • rotJ x := by
  apply plane_ext <;> simp [rot6_apply0,rot6_apply1,rotJ_apply0,rotJ_apply1] <;> ring

lemma retreat_six (k : Fin 6) :
    pt (eu (k-1)) = (1/2:ℝ) • pt (eu k) - (√3/2) • rotJ (pt (eu k)) := by
  have e : eu (k-1)+eu (k+1) = eu k := by revert k; decide
  have h := congrArg pt e
  change triPoint 1 _ = _ at h
  rw [triPoint_add] at h
  change Rigid.T (eu (k-1)) + Rigid.T (eu (k+1)) = Rigid.T (eu k) at h
  rw [Rigid.unit_next,expand_six] at h
  change Rigid.T (eu (k-1)) = (1/2:ℝ) • Rigid.T (eu k) - (√3/2) • rotJ (Rigid.T (eu k))
  linear_combination (norm := module) h

lemma turn_comp (s t : ℝ) (x : Plane) : rotP (s+t) x = rotP s (rotP t x) := by
  apply plane_ext <;> simp [rotP_apply0,rotP_apply1,cos_add,sin_add] <;> ring

lemma turn_zero (x : Plane) : rotP 0 x = x := by
  apply plane_ext <;> simp [rotP_apply0,rotP_apply1]

lemma normal_turn (s : ℝ) (x : Plane) : rotP s (rotJ x) = rotJ (rotP s x) := by
  apply plane_ext <;> simp [rotP_apply0,rotP_apply1,rotJ_apply0,rotJ_apply1] <;> ring

lemma ext_direction {A B : Plane → Plane} {d : Plane} (hd : ‖d‖ = 1)
    (e : A d = B d) (f : A (rotJ d) = B (rotJ d))
    (a : ∀ u v : Plane, ∀ s t : ℝ, A (s • u + t • v) = s • A u + t • A v)
    (b : ∀ u v : Plane, ∀ s t : ℝ, B (s • u + t • v) = s • B u + t • B v) :
    A = B := by
  funext x
  rw [unit_expand d x hd,a,b,e,f]

end Orient.Vib
