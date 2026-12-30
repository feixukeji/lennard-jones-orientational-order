import Order.PatchLine
import Order.MarkedBound

/-! Differentiate two entries and, if requested, erase a third label.
This also covers two derivatives at the same moving site. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {η δ : ℝ} {U : Correction} {z : Patch} {S : Finset Lattice} {r i j : Lattice}

lemma plane_entry (h : PlaneNorm η U δ) (sep : Vib.Apart η z S)
    (mi : i ∈ S) (mj : j ∈ S) (d e : Fin 2) :
    |Vib.secondAt U z S i d j e| ≤ δ * Vib.markWeight ![z i,z j] := by
  let o : Fin 2 → Vib.Mark := ![(i,some d),(j,some e)]
  have w := Vib.patch_bound h sep o (by decide) (by decide)
    (by intro k; fin_cases k <;> simp [o,mi,mj])
    (by intro a b; fin_cases a <;> simp [o])
  have eq : (fun k => z (o k).1) = ![z i,z j] := by funext a; fin_cases a <;> rfl
  rw [eq,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at w
  exact w

lemma insert_entry (h : PlaneNorm η U δ) (sep : Vib.Apart η z (insert r S))
    (hr : r ∉ S) (mi : i ∈ S) (mj : j ∈ S) (d e : Fin 2) :
    |Vib.secondAt U z (insert r S) i d j e - Vib.secondAt U z S i d j e| ≤
      δ * Vib.markWeight ![z r,z i,z j] := by
  let o : Fin 3 → Vib.Mark := ![(r,none),(i,some d),(j,some e)]
  have hi : r ≠ i := (ne_of_mem_of_not_mem mi hr).symm
  have hj : r ≠ j := (ne_of_mem_of_not_mem mj hr).symm
  have w := Vib.patch_bound h sep o (by decide) (by decide)
    (by intro k; fin_cases k <;> simp [o,mi,mj])
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [o,hi,hj])
  have eq : (fun k => z (o k).1) = ![z r,z i,z j] := by funext a; fin_cases a <;> rfl
  rw [eq,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero] at w
  change |Vib.secondAt U z (insert r S) i d j e -
    Vib.secondAt U z ((insert r S).erase r) i d j e| ≤ _ at w
  rwa [erase_insert hr] at w

private lemma coordinate {x y u : ℝ} {X Y B : ℝ}
    (hx : |x| ≤ X) (hy : |y| ≤ Y) (hu : |u| ≤ B) :
    |x*y*u| ≤ (X^2+Y^2)/2*B := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul ((mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans
    (by linarith [sq_nonneg (X-Y)])) hu (abs_nonneg _) (by positivity)

lemma absolute_form {H : Lattice → Fin 2 → Lattice → Fin 2 → ℝ}
    {B : Lattice → Lattice → ℝ} (v : Patch)
    (bound : ∀ i ∈ S, ∀ j ∈ S, ∀ d b, |H i d j b| ≤ B i j) :
    |∑ i ∈ S, ∑ d, ∑ j ∈ S, ∑ b, v i d * v j b * H i d j b| ≤
      2*((∑ i ∈ S, ‖v i‖^2 * ∑ j ∈ S, B i j) + ∑ j ∈ S, ‖v j‖^2 * ∑ i ∈ S, B i j) := by
  have point (i) (mi : i ∈ S) (j) (mj : j ∈ S) (d b) :=
    coordinate (show |v i d| ≤ ‖v i‖ by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _)
      (show |v j b| ≤ ‖v j‖ by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _)
      (bound i mi j mj d b)
  simp only [mul_sum]
  conv_rhs => arg 2; rhs; rw [sum_comm]
  rw [← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i mi => ?_)
  rw [sum_comm,← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j mj => ?_)
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith only [point i mi j mj 0 0,point i mi j mj 0 1,point i mi j mj 1 0,point i mi j mj 1 1]

end Orient.Swap.Str
