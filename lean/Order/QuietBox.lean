import Order.SmallLists
import Orient.Rec.Fibre.Gradient

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete FinVol

private lemma box_columns (x y : Plane) : frob (columns x y) ≤ 2 * (‖x‖ + ‖y‖) := by
  let z := (√3)⁻¹ • ((2 : ℝ) • y - x)
  have hz : ‖z‖ ≤ 2 * ‖y‖ + ‖x‖ := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num)))).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have m : frob (columns x y) ≤ ‖x‖ + ‖z‖ := by
    change √(‖x‖^2 + ‖z‖^2) ≤ _
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [mul_nonneg (norm_nonneg x) (norm_nonneg z)]
  linarith only [hz, m]

-- The vertical differences are the horizontal ones on the transposed square.
private lemma box_swap (X : Patch) (s : ℕ) :
    grad X s 0 = columns (grad X s 0).1 (grad (X ∘ Prod.swap) s 0).1 := by
  let Y : Patch := X ∘ Prod.swap
  have flip (i j : ℕ) :
      (cell X (i,j)).2 = (√3)⁻¹ • ((2 : ℝ) • (cell Y (j,i)).1 - (cell X (i,j)).1) := by
    simp only [cell, columns, Prod.smul_snd, Prod.smul_fst, Y, Function.comp_apply,
      Prod.mk_add_mk, Prod.swap_prod_mk]
    module
  have vertical : (grad Y s 0).1 =
      ((s : ℝ)^2)⁻¹ • ∑ i ∈ range s, ∑ j ∈ range s, (cell Y (j,i)).1 := by
    simp only [grad, zero_add, Prod.smul_fst, Prod.fst_sum]
    rw [sum_comm]
  refine Prod.ext rfl ?_
  change (grad X s 0).2 = (√3)⁻¹ • ((2 : ℝ) • (grad Y s 0).1 - (grad X s 0).1)
  rw [vertical]
  simp only [grad, zero_add, Prod.smul_snd, Prod.snd_sum, Prod.smul_fst, Prod.fst_sum,
    flip, ← smul_sum, sum_sub_distrib]
  module

private lemma box_grad {X : Patch} (h : ∀ i, ‖X i‖ ≤ 1) {s : ℕ} (hs : 0 < s) (v : Lattice) :
    (s : ℝ) * frob (grad X s v) ≤ 8 := by
  have row {Y : Patch} (hy : ∀ i, ‖Y i‖ ≤ 1) : ‖(grad Y s 0).1‖ ≤ 2 / (s : ℝ) := by
    have t := Rec.Fibre.trace_diff (X := Y) (Y := 0) (D := 1) hs
      (fun i _ => by simpa using hy i)
    have z : (grad 0 s 0).1 = 0 := by simp [grad, cell, columns]
    rwa [z, sub_zero, mul_one] at t
  let Y : Patch := fun w => X (v + w)
  have shift : grad X s v = grad Y s 0 := by simp only [grad, cell, Y, zero_add, add_assoc]
  have a := row (Y := Y) (fun i => h _)
  have b := row (Y := Y ∘ Prod.swap) (fun i => h _)
  rw [shift, box_swap, ← le_div_iff₀' (by positivity)]
  refine (box_columns _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring)

private lemma box_test {X : Patch} (h : ∀ i, ‖X i‖ ≤ 1) {s : ℕ} (hs : 0 < s)
    {f : Patch → Plane × Plane} (hf : f ∈ tests s) :
    (s : ℝ) * frob (f X) ≤ 16 := by
  have diff (A B : Plane × Plane) : frob (A - B) ≤ frob A + frob B := by
    rw [← four_norm, ← four_norm, ← four_norm, map_sub]
    exact norm_sub_le _ _
  simp only [tests, List.mem_flatMap, List.mem_append, List.mem_map] at hf
  obtain ⟨k, _, b, _, m⟩ := hf
  let Y := X ∘ turn k b
  have hy (w) : ‖Y w‖ ≤ 1 := h _
  rcases m with ⟨v, _, rfl⟩ | m
  · let o := -(s : ℤ) • v
    change (s : ℝ) * frob (grad Y s 0 - grad Y (2*s) o) ≤ 16
    refine (mul_le_mul_of_nonneg_left (diff _ _) (Nat.cast_nonneg _)).trans ?_
    have large := box_grad hy (by positivity : 0 < 2*s) o
    push_cast at large
    linarith only [large, box_grad hy hs 0]
  split at m
  · rename_i one
    subst s
    obtain rfl := List.mem_singleton.mp m
    let A := Y (1,0) - Y 0
    let B := Y (0,1) - Y 0
    let C := Y (-1,1) - Y 0
    change ((1 : ℕ) : ℝ) * frob (columns A B - columns (B-C) B) ≤ 16
    rw [Nat.cast_one, one_mul]
    have step (i j) : ‖Y i - Y j‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hy i, hy j])
    have ha : ‖A‖ ≤ 2 := step _ _
    have hb : ‖B‖ ≤ 2 := step _ _
    have hc : ‖B-C‖ ≤ 2 := by unfold B C; rw [sub_sub_sub_cancel_right]; exact step _ _
    refine (diff _ _).trans ?_
    linarith only [box_columns A B, box_columns (B-C) B, ha, hb, hc]
  contradiction

theorem quiet_box {a : Params} {M : ℕ} (big : 1000 ≤ a.b*√a.β)
    (n top : ℕ) (u : Field M) (h : ∀ i, ‖u i‖ ≤ 1) : active a n top u = 0 := by
  have pos : 0 < a.b * √a.β := by linarith only [big]
  have hb : 0 < a.b := pos_of_mul_pos_left pos (Real.sqrt_nonneg _)
  rw [active_eq hb]
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
  have inside (w : Lattice) : ‖periodic u i w‖ ≤ 1 := by
    rw [reindex ((Nat.zero_le _).trans_lt i.1.isLt)]
    exact h _
  have bound := box_test inside (by positivity : 0 < 2^k) (List.get_mem (tests (2^k)) j)
  push_cast at bound
  have quiet : ‖wallMap a i k j u‖ ≤ 1/2 := by
    rw [wallMap_norm hb, div_le_iff₀ pos]
    have root : √((2 : ℝ)^k) ≤ 2^k := Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (by norm_num)))
    refine (mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg _)).trans ?_
    exact bound.trans (by linarith only [big])
  rw [Radial.cut, ite_eq_left (by linarith only [quiet, (Radial.join_mem n).1]), Radial.flat quiet]

end Orient.Vib.Mod
