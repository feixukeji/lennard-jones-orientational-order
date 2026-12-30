import LJ.Contact
import LJ.Radial
import LJ.Num.Pure

/-! # Proofs of `SharpMinorant` and `PureMinorant` from the certificates -/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat Node)

theorem sharpMinorant_of_certificate (cert : Certificate) : SharpMinorant := by
  obtain ⟨D⟩ := auxData_of_certificate cert
  have ha := aLJ_pos
  have hs : ∀ x : Plane, x ≠ 0 → 0 < ‖x‖ ^ 2 / aLJ ^ 2 := fun x hx => by
    have := norm_pos_iff.mpr hx
    positivity
  have hV : ∀ x : Plane, V ‖x‖ = W (‖x‖ ^ 2 / aLJ ^ 2) := fun x => V_eq_W (by field_simp)
  refine ⟨D.main.fn aLJ, D.main.isPosDefRadial ha D.g_nonneg, fun x hx => ?_, ?_, ?_,
    D.main.fn_decay ha D.main.C_nonneg D.main.bound_f, fun x hx he => ?_, fun ξ hξ => ?_⟩
  · rw [hV]; exact D.le_W _ (hs x hx)
  · simp [RadialPair.fn, D.f_zero]
  · rw [D.main.fourier_fn ha]; simp [D.g_zero_zero]
  · rw [hV] at he
    obtain ⟨n, hn⟩ := D.eq_W _ (hs x hx) he
    exact ⟨n.val, hn⟩
  · rw [D.main.fourier_fn ha, Complex.ofReal_eq_zero] at hξ
    have hb := b_pos
    have hg : D.main.g (aLJ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) = 0 := by
      rcases mul_eq_zero.mp hξ with h | h
      · exact absurd h (by positivity)
      · exact h
    have hb2 : 3 / 4 * aLJ ^ 2 * ‖ξ‖ ^ 2 = aLJ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 := by rw [b_sq]; ring
    rw [hb2]
    rcases (by positivity : 0 ≤ aLJ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2).eq_or_lt with h0 | h0
    · exact ⟨0, by rw [← h0]; simp⟩
    · obtain ⟨n, hn⟩ := D.g_zero _ h0 hg
      exact ⟨n.val, hn⟩

/-- `|V_L(s)| ≤ D (1 + s)⁻⁶` for the pure power. -/
lemma pure_decay_VL : ∃ D, 0 ≤ D ∧ ∀ s, 0 ≤ s → |@VL purePot s| ≤ D / (1 + s) ^ 6 := by
  letI := purePot
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_VL.continuousOn
  refine decay_of_bounds (M := M) (C := 1) (fun s h0 h1 => hM s ⟨h0, h1⟩) (fun s hs => ?_)
  have hs0 : 0 < s := by linarith
  have e : VL s = 1 / 120 * ∫ τ in (0 : ℝ)..tau0, τ ^ 5 * Real.exp (-τ * s) := by
    unfold VL
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    change ((1 : ℝ) * τ ^ 5 / 120 - 0 * τ ^ 2) * _ = _
    ring
  have h0 : 0 ≤ ∫ τ in (0 : ℝ)..tau0, τ ^ 5 * Real.exp (-τ * s) :=
    intervalIntegral.integral_nonneg tau0_pos.le fun τ hτ =>
      mul_nonneg (pow_nonneg hτ.1 5) (Real.exp_pos _).le
  have h1 := integral_pow_mul_exp_le 5 hs0 tau0_pos.le
  have h5 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h5] at h1
  rw [e, abs_of_nonneg (by positivity)]
  calc 1 / 120 * ∫ τ in (0 : ℝ)..tau0, τ ^ 5 * Real.exp (-τ * s)
      ≤ 1 / 120 * (120 / s ^ (5 + 1)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 1 / s ^ 6 := by ring

theorem pureMinorant_of_certificate (cert : @Certificate purePot) : PureMinorant := by
  letI := purePot
  obtain ⟨⟨x1, x2⟩, hx⟩ := cert.bijective.2 rhs
  have hc := contact_of_sys hx
  have hs := signs_of_certificate cert hx
  have hW : ∀ s : ℝ, W s = (s ^ 6)⁻¹ := fun s => by
    change (1 : ℝ) * (s ^ 6)⁻¹ - 2 * 0 * (s ^ 3)⁻¹ = _
    ring
  have hZ : ∑' p : NZ, W (hexNat p.1) = zetaA2 12 := by
    rw [zetaA2_twelve]; exact tsum_congr fun p => hW _
  have hZ' : ∑' p : NZ, (hexNat p.1 : ℝ) * W' (hexNat p.1) = -(6 * zetaA2 12) := by
    rw [zetaA2_twelve, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun p => ?_
    have h0 : (hexNat p.1 : ℝ) ≠ 0 := by
      have := one_le_hexNat p
      positivity
    change (hexNat p.1 : ℝ) * ((1 : ℝ) * (-6 * ((hexNat p.1 : ℝ) ^ 7)⁻¹) -
      2 * 0 * (-3 * ((hexNat p.1 : ℝ) ^ 4)⁻¹)) = _
    field_simp
    ring
  have hZpos := zetaA2_twelve_pos
  obtain ⟨V0, hV0, hVb⟩ := pure_decay_VL
  obtain ⟨E0, hE0, hEb⟩ := bound_damped (data1 x1) (data2 x2) 6
  have hdec : ∀ s, 0 ≤ s →
      |(mkPair 1 (data1 x1) (data2 x2)).f s| ≤ (V0 + E0) / (1 + s) ^ 6 := fun s hs' =>
    combine_bound hs' (hVb s hs') (hEb s hs').1 1 (by rw [abs_one, one_mul])
  set P := mkPair 1 (data1 x1) (data2 x2) with hP
  have g0 : P.g 0 = 6 * zetaA2 12 := by rw [hc.g_zero, hZ', neg_neg]
  have f0 : P.f 0 = 5 * zetaA2 12 := by rw [hc.f_zero, g0, hZ]; ring
  have hg : ∀ y, 0 ≤ y → 0 ≤ P.g y := fun y hy => by
    rcases hy.eq_or_lt with h | h
    · rw [← h, g0]; positivity
    · exact hs.g_nonneg y h
  have hpow : ∀ x : Plane, ((‖x‖ ^ 2 / 1 ^ 2) ^ 6)⁻¹ = (‖x‖ ^ 12)⁻¹ := fun x => by
    rw [one_pow, div_one, ← pow_mul]
  refine ⟨P.fn 1, P.isPosDefRadial one_pos hg, fun x hx0 => ?_,
    P.fn_decay one_pos (add_nonneg hV0 hE0) hdec, fun p hp => ?_, fun ξ hξ hd => ?_, ?_, ?_⟩
  · have h1 : 0 < ‖x‖ ^ 2 / 1 ^ 2 := by
      have := norm_pos_iff.mpr hx0
      positivity
    have h2 := hs.le_W _ h1
    rwa [hW, hpow] at h2
  · have e : ‖triPoint 1 p‖ ^ 2 / 1 ^ 2 = ((OAI.SharpPlanar.hexNode p hp).val : ℝ) := by
      rw [norm_triPoint_sq, one_pow, one_mul, div_one]; rfl
    rw [← hpow, ← hW]
    unfold RadialPair.fn
    rw [e]
    exact hc.f_node _
  · obtain ⟨q, hq⟩ := dual_norm hd
    have hb := b_pos
    have hn := norm_pos_iff.mpr hξ
    have hq0 : q ≠ 0 := by
      rintro rfl
      have h0 : hexNat (0 : ℤ × ℤ) = 0 := by decide
      rw [h0, Nat.cast_zero] at hq
      exact absurd hq (by positivity)
    rw [P.fourier_fn one_pos, hq]
    have h1 : P.g (hexNat q) = 0 := hc.g_node (OAI.SharpPlanar.hexNode q hq0)
    rw [h1]; simp
  · unfold RadialPair.fn
    rw [norm_zero, zero_pow two_ne_zero, zero_div]
    exact f0
  · rw [P.fourier_fn one_pos, norm_zero, zero_pow two_ne_zero, mul_zero, g0]
    unfold OAI.SharpPlanar.b
    congr 1
    ring

end LJ
