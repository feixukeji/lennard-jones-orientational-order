import LJExp.Lower
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The second difference of the potential

`V(z + δ) + V(z - δ) - 2 V(z) ≤ C |δ|² |z|⁻² (|z|^{-m} + |z|^{-n})` for `|δ| ≤ |z|/2`.
-/

open Set

namespace LJ.Exp

open LJ LJ.Local

variable {m n : ℝ}

/-- Second order Taylor expansion of `τ^{-q}` at `1`. -/
lemma taylor_rpow {q : ℝ} (hq : 0 < q) : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 1 / 4 ≤ τ → τ ≤ 9 / 4 →
    |τ ^ (-q) - 1 + q * (τ - 1)| ≤ C * (τ - 1) ^ 2 := by
  set C₁ : ℝ := (q + 1) * (1 / 4) ^ (-q - 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hpos : ∀ s ∈ Icc (1 / 4 : ℝ) (9 / 4), 0 < s := fun s hs => by linarith [hs.1]
  have h1mem : (1 : ℝ) ∈ Icc (1 / 4 : ℝ) (9 / 4) := by constructor <;> norm_num
  -- the first derivative
  have hg : ∀ s ∈ Icc (1 / 4 : ℝ) (9 / 4), |s ^ (-q - 1) - 1| ≤ C₁ * |s - 1| := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u : ℝ => u ^ (-q - 1))
      (f' := fun u => (-q - 1) * u ^ (-q - 1 - 1)) (C := C₁) (s := Icc (1 / 4 : ℝ) (9 / 4))
      (fun u hu => (Real.hasDerivAt_rpow_const (Or.inl (hpos u hu).ne')).hasDerivWithinAt)
      (fun u hu => by
        have h2 : u ^ (-q - 1 - 1) ≤ (1 / 4 : ℝ) ^ (-q - 2) := by
          rw [show -q - 1 - 1 = -q - 2 by ring]
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_neg (show -q - 1 < 0 by linarith),
          abs_of_pos (Real.rpow_pos_of_pos (hpos u hu) _), hC₁]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q + 1 by linarith)
        linarith)
      (convex_Icc _ _) h1mem hs
    simpa [Real.norm_eq_abs] using h
  refine ⟨q * C₁, by positivity, fun τ h1 h2 => ?_⟩
  have hτ : τ ∈ Icc (1 / 4 : ℝ) (9 / 4) := ⟨h1, h2⟩
  have hsub : uIcc 1 τ ⊆ Icc (1 / 4 : ℝ) (9 / 4) := (convex_Icc _ _).ordConnected.uIcc_subset h1mem hτ
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => u ^ (-q) - 1 + q * (u - 1))
    (f' := fun u => -q * u ^ (-q - 1) + q) (C := q * C₁ * |τ - 1|) (s := uIcc 1 τ)
    (fun u hu => by
      have h3 := Real.hasDerivAt_rpow_const (p := -q) (Or.inl (hpos u (hsub hu)).ne')
      have h4 := (h3.sub_const 1).add (((hasDerivAt_id u).sub_const 1).const_mul q)
      have h5 : HasDerivAt (fun u : ℝ => u ^ (-q) - 1 + q * (u - 1)) (-q * u ^ (-q - 1) + q * 1) u := h4
      rw [mul_one] at h5
      exact h5.hasDerivWithinAt)
    (fun u hu => by
      have h3 := hg u (hsub hu)
      have h4 : |u - 1| ≤ |τ - 1| := abs_sub_left_of_mem_uIcc hu
      have e : -q * u ^ (-q - 1) + q = -q * (u ^ (-q - 1) - 1) := by ring
      rw [Real.norm_eq_abs, e, abs_mul, abs_neg, abs_of_pos hq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hC₁0.le)) hq.le)
    (convex_uIcc 1 τ) left_mem_uIcc right_mem_uIcc
  simp only [Real.one_rpow, sub_self, mul_zero, add_zero, sub_zero, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, abs_mul_abs_self]; ring

/-- The second difference of `|z|^{-s}`. -/
lemma second_rpow {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧ ∀ z δ : Plane, z ≠ 0 → ‖δ‖ ≤ ‖z‖ / 2 →
    |‖z + δ‖ ^ (-s) + ‖z - δ‖ ^ (-s) - 2 * ‖z‖ ^ (-s)| ≤
      C * (‖δ‖ ^ 2 * (‖z‖ ^ 2)⁻¹) * ‖z‖ ^ (-s) := by
  obtain ⟨C, hC, hT⟩ := taylor_rpow (q := s / 2) (by linarith)
  refine ⟨s + 25 / 2 * C, by positivity, fun z δ hz hδ => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set u := ‖z‖ ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hδ0 := norm_nonneg δ
  have hpow : ∀ w : Plane, ‖w‖ ^ (-s) = u ^ (-(s / 2)) * (‖w‖ ^ 2 / u) ^ (-(s / 2)) := by
    intro w
    rw [← Real.mul_rpow hu0.le (by positivity), mul_div_cancel₀ _ hu0.ne',
      ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
    congr 1; push_cast; ring
  have hzs : ‖z‖ ^ (-s) = u ^ (-(s / 2)) := by rw [hpow z, ← hu, div_self hu0.ne', Real.one_rpow, mul_one]
  set τ₁ := ‖z + δ‖ ^ 2 / u with hτ₁
  set τ₂ := ‖z - δ‖ ^ 2 / u with hτ₂
  have hsum : (τ₁ - 1) + (τ₂ - 1) = 2 * (‖δ‖ ^ 2 * u⁻¹) := by
    have h := parallelogram_law_with_norm ℝ z δ
    rw [hτ₁, hτ₂]
    field_simp
    nlinarith
  have hrange : ∀ w : Plane, ‖w - z‖ = ‖δ‖ → 1 / 4 ≤ ‖w‖ ^ 2 / u ∧ ‖w‖ ^ 2 / u ≤ 9 / 4 ∧
      (‖w‖ ^ 2 / u - 1) ^ 2 ≤ 25 / 4 * (‖δ‖ ^ 2 * u⁻¹) := by
    intro w hw
    have h1 : ‖w‖ ≤ ‖z‖ + ‖δ‖ := by
      have := norm_add_le (w - z) z
      rw [sub_add_cancel, hw] at this; linarith
    have h2 : ‖z‖ - ‖δ‖ ≤ ‖w‖ := by
      have := norm_sub_norm_le z w
      rw [norm_sub_rev, hw] at this; linarith
    have hw0 := norm_nonneg w
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ hu0, hu]; nlinarith
    · rw [div_le_iff₀ hu0, hu]; nlinarith
    · have h3 : |‖w‖ ^ 2 - u| ≤ 5 / 2 * (‖z‖ * ‖δ‖) := by
        rw [hu, abs_le]; constructor <;> nlinarith
      have h4 : (‖w‖ ^ 2 - u) ^ 2 ≤ 25 / 4 * (u * ‖δ‖ ^ 2) := by
        have := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs] at this
        refine this.trans (le_of_eq ?_)
        rw [hu]; ring
      have e : (‖w‖ ^ 2 / u - 1) ^ 2 = (‖w‖ ^ 2 - u) ^ 2 / u ^ 2 := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      refine h4.trans (le_of_eq ?_)
      field_simp
  obtain ⟨a1, a2, a3⟩ := hrange (z + δ) (by simp)
  obtain ⟨b1, b2, b3⟩ := hrange (z - δ) (by rw [sub_sub_cancel_left, norm_neg])
  have ht1 := hT τ₁ a1 a2
  have ht2 := hT τ₂ b1 b2
  rw [hpow (z + δ), hpow (z - δ), hzs]
  have hU : 0 < u ^ (-(s / 2)) := Real.rpow_pos_of_pos hu0 _
  have e : u ^ (-(s / 2)) * τ₁ ^ (-(s / 2)) + u ^ (-(s / 2)) * τ₂ ^ (-(s / 2)) -
      2 * u ^ (-(s / 2)) = (τ₁ ^ (-(s / 2)) + τ₂ ^ (-(s / 2)) - 2) * u ^ (-(s / 2)) := by ring
  rw [e, abs_mul, abs_of_pos hU]
  refine mul_le_mul_of_nonneg_right ?_ hU.le
  have hw : 0 ≤ ‖δ‖ ^ 2 * u⁻¹ := by positivity
  have c1 := mul_le_mul_of_nonneg_left a3 hC.le
  have c2 := mul_le_mul_of_nonneg_left b3 hC.le
  rw [abs_le] at ht1 ht2 ⊢
  constructor <;> nlinarith [ht1.1, ht1.2, ht2.1, ht2.2]

/-- `|z|^{-m} + |z|^{-n}`. -/
noncomputable def psi (m n r : ℝ) : ℝ := r ^ (-m) + r ^ (-n)

lemma psi_nonneg (m n : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ psi m n r :=
  add_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg hr _)

/-- The second difference of the potential. -/
theorem second_V (hn : 2 < n) (hm : n < m) : ∃ C : ℝ, 0 < C ∧ ∀ z δ : Plane, z ≠ 0 →
    ‖δ‖ ≤ ‖z‖ / 2 → Gen.V m n ‖z + δ‖ + Gen.V m n ‖z - δ‖ - 2 * Gen.V m n ‖z‖ ≤
      C * (‖δ‖ ^ 2 * (‖z‖ ^ 2)⁻¹) * psi m n ‖z‖ := by
  have hmn : 0 < m - n := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := second_rpow hm0
  obtain ⟨C₂, hC₂, h2⟩ := second_rpow hn0
  refine ⟨(n * C₁ + m * C₂) / (m - n), by positivity, fun z δ hz hδ => ?_⟩
  have a1 := (abs_le.mp (h1 z δ hz hδ)).2
  have a2 := (abs_le.mp (h2 z δ hz hδ)).1
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have p1 : 0 < ‖z‖ ^ (-m) := Real.rpow_pos_of_pos hz0 _
  have p2 : 0 < ‖z‖ ^ (-n) := Real.rpow_pos_of_pos hz0 _
  set q := ‖δ‖ ^ 2 * (‖z‖ ^ 2)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  unfold Gen.V psi
  have e : (n * ‖z + δ‖ ^ (-m) - m * ‖z + δ‖ ^ (-n)) / (m - n) +
      (n * ‖z - δ‖ ^ (-m) - m * ‖z - δ‖ ^ (-n)) / (m - n) -
      2 * ((n * ‖z‖ ^ (-m) - m * ‖z‖ ^ (-n)) / (m - n)) =
      (n * (‖z + δ‖ ^ (-m) + ‖z - δ‖ ^ (-m) - 2 * ‖z‖ ^ (-m)) -
        m * (‖z + δ‖ ^ (-n) + ‖z - δ‖ ^ (-n) - 2 * ‖z‖ ^ (-n))) / (m - n) := by ring
  have e2 : (n * C₁ + m * C₂) / (m - n) * q * (‖z‖ ^ (-m) + ‖z‖ ^ (-n)) =
      ((n * C₁ + m * C₂) * q * (‖z‖ ^ (-m) + ‖z‖ ^ (-n))) / (m - n) := by ring
  rw [e, e2]
  refine div_le_div_of_nonneg_right ?_ hmn.le
  have b1 := mul_le_mul_of_nonneg_left a1 hn0.le
  have b2 := mul_le_mul_of_nonneg_left a2 hm0.le
  have b3 : 0 ≤ n * C₁ * q * ‖z‖ ^ (-n) := by positivity
  have b4 : 0 ≤ m * C₂ * q * ‖z‖ ^ (-m) := by positivity
  nlinarith

end LJ.Exp
