import Order.OldTestJetsPolar
import Order.OldTestJetsRegular

noncomputable section
open LJ LJ.Local Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

variable {a : Params} {j d : ℕ} {l : ℝ} {p : Period} {z : Plane}
  {Y C M : Cloud} {f F : Patch} {X : Cloud}

def angleAt (a : Params) (j : ℕ) (p : Period) (z : Plane) (C : Cloud) (f : Patch) (u : Map) :=
  angle (a.R j) p (channel a j p z C f u)

def gate (a : Params) (j : ℕ) (l : ℝ) (p : Period) (z : Plane) (C : Cloud) (f : Patch) :=
  fun u => fitCap l (matrix (a.R j) p (channel a j p z C f u))

variable (h : Data a j l p z Y C M f F)
include h

lemma differences (rot : Rot X (a.R j) d (angleAt a j p z C f)) :
    Differences a j X (max 5 d+1+1)
      (shiftedPatch p M (extend (patch (a.R j) true)) F)
      (fun u => motion (a.R j) l p (channel a j p z C f u)) := by
  intro i hi
  have r : 2 ≤ (a.R j:ℝ) := by linarith only [h.hr]
  have size : ‖triPoint l i‖ ≤ (a.R j:ℝ)^2 := by
    refine (tri_radius l h.pos i).trans ?_
    have radius : (rad i:ℝ) ≤ 8*a.R j := by exact_mod_cast ext_radius (by have := h.big; omega) hi
    have small : 16*l ≤ a.R j := by linarith only [h.ub,h.ksmall,h.pos]
    calc
      _ ≤ 2*l*(8*a.R j) := mul_le_mul_of_nonneg_left radius (mul_nonneg zero_le_two h.pos.le)
      _ = 16*l*a.R j := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)).trans_eq (pow_two _).symm
  have ref := ((centre_coord h X).raise h.one (le_max_left 5 d)).add
    ((rot _ size).raise h.one (le_max_right 5 d)) r
  refine (((field_coord h X i).raise h.one (by omega : 2 ≤ max 5 d+1)).sub ref r).congr
    (.of_forall fun u => ?_)
  simp only [relativeField,Pi.sub_apply,shiftedPatch,ite_eq_left hi,motion,angleAt]
  abel

lemma gate_args (rot : Rot X (a.R j) d (angleAt a j p z C f)) :
    let B := fun u => matrix (a.R j) p (channel a j p z C f u) -
      Rec.basisFit l (angleAt a j p z C f u)
    V X (a.R j) (max 5 d+1) (fun u => (B u).1) ∧
    V X (a.R j) (max 5 d+1) (fun u => (B u).2) := by
  intro B
  have r : 2 ≤ (a.R j:ℝ) := by linarith only [h.hr]
  have ub : l ≤ (a.R j:ℝ)^2 :=
    (show l ≤ a.R j by linarith only [h.ub,h.ksmall,h.pos]).trans (le_self_pow₀ h.one (by decide))
  have nx : ‖(!₂[l,0] : Plane)‖ ≤ (a.R j:ℝ)^2 := by
    refine le_trans (b := l) ?_ ub
    apply le_of_sq_le_sq _ h.pos.le
    simp [norm_sq_coord]
  have ny : ‖(!₂[0,l] : Plane)‖ ≤ (a.R j:ℝ)^2 := by
    refine le_trans (b := l) ?_ ub
    apply le_of_sq_le_sq _ h.pos.le
    simp [norm_sq_coord]
  obtain ⟨a₁,a₂⟩ := matrix_coord h X
  exact ⟨(a₁.raise h.one (le_max_left _ d)).sub ((rot _ nx).raise h.one (le_max_right 5 _)) r,
    (a₂.raise h.one (le_max_left _ d)).sub ((rot _ ny).raise h.one (le_max_right 5 _)) r⟩

lemma fit_width : WidthOK (a.R j) (l/100) := by
  have rp := zero_lt_one.trans_le h.one
  refine ⟨?_,?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right h.length (by norm_num : (0:ℝ) ≤ 100))
    rw [div_eq_mul_inv,← mul_inv,pow_two]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith only [h.hr]) rp.le)
  exact le_trans (by linarith only [h.pos,h.ub,h.ksmall] : 2*(l/100) ≤ a.R j)
    (le_self_pow₀ h.one (by decide))

end Orient.Swap.Jet.OldTest
