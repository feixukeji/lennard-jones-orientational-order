import LJ.Gen.Sharp
import LJLocal.StatementGenMin
import LJLocal.GenBase

/-! # Theorem 1.2 for all exponents, and the corollary on pure powers -/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ.Gen

open LJ
open OAI.SharpPlanar (b b_pos b_sq hexNat hexNode)

lemma arg_pos {a : ℝ} (ha : 0 < a) {x : Plane} (hx : x ≠ 0) : 0 < ‖x‖ ^ 2 / a ^ 2 := by
  have := norm_pos_iff.mpr hx
  positivity

/-- The mixture for `V m n` is a sharp minorant. -/
theorem isSharpMinorant {m n : ℝ} (hn : 2 < n) (hm : n < m) {P Q : ℝ → RadialPair} {C : ℝ}
    (F : IsFam P Q C) :
    IsSharpMinorant m n (IsRad.fn ((pair hn hm).weight.H Q) (spacing m n)) := by
  have ha := spacing_pos hn hm
  set L := pair hn hm with hL
  set w := L.weight with hw
  have hrad := w.isRad_H F
  obtain ⟨D, hD⟩ := L.weight_decay
  obtain ⟨D', hD', hdec⟩ := w.H_decay F L.q0.le hD
  have hq : L.q = n / 2 := rfl
  have hV : ∀ x : Plane, x ≠ 0 → V m n ‖x‖ = w.pot (‖x‖ ^ 2 / spacing m n ^ 2) := fun x hx => by
    rw [L.weight_pot (arg_pos ha hx), V_eq hn hm (norm_pos_iff.mpr hx)]
  refine ⟨hrad.isPosDefRadial ha fun y hy => w.G_nonneg F hy,
    fun x hx => ?_, ?_, ?_, ?_, fun x hx he => ?_, fun ξ hξ => ?_⟩
  · rw [hV x hx]; exact w.H_le F (arg_pos ha hx)
  · have h1 := w.H_zero F L.rho_Th0.1
    have h2 : ∫ u in Ioi 0, w.rho u * Th 0 u = ∑' p : NZ, L.v (hexNat p.1) := L.rho_Th0.2
    rw [L.weight_W, h2] at h1
    unfold IsRad.fn
    rw [norm_zero, zero_pow two_ne_zero, zero_div, h1, e_eq hn hm]
    ring
  · rw [hrad.fourier_fn ha, norm_zero, zero_pow two_ne_zero, mul_zero, w.G_zero F, L.weight_W]
    simp
  · obtain ⟨C', hC'⟩ := IsRad.fn_decay ha hD' L.q0.le hdec
    refine ⟨C', fun x => ?_⟩
    have := hC' x
    rwa [hq, show 2 * (n / 2) = n by ring] at this
  · rw [hV x hx] at he
    obtain ⟨k, hk⟩ := w.H_eq F (arg_pos ha hx) he
    exact ⟨k.val, hk⟩
  · rw [hrad.fourier_fn ha, Complex.ofReal_eq_zero] at hξ
    have hb := b_pos
    have hg : w.G Q (spacing m n ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) = 0 := by
      rcases mul_eq_zero.mp hξ with h | h
      · exact absurd h (by positivity)
      · exact h
    have hb2 : 3 / 4 * spacing m n ^ 2 * ‖ξ‖ ^ 2 = spacing m n ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 := by
      rw [b_sq]; ring
    rw [hb2]
    rcases (by positivity : 0 ≤ spacing m n ^ 2 * b ^ 2 * ‖ξ‖ ^ 2).eq_or_lt with h0 | h0
    · exact ⟨0, by rw [← h0]; simp⟩
    · obtain ⟨k, hk⟩ := w.G_eq_zero F h0 hg
      exact ⟨k.val, hk⟩

theorem sharpMinorants : SharpMinorants := fun _ _ hn hm =>
  let ⟨_, _, _, F⟩ := exists_isFam
  ⟨_, isSharpMinorant hn hm F⟩

theorem pureMinorants : PureMinorants := by
  intro q hq
  obtain ⟨P, Q, C, F⟩ := exists_isFam
  set w := pureWeight q hq with hw
  have hrad := w.isRad_H F
  obtain ⟨D, hD⟩ := pure_decay hq
  obtain ⟨D', hD', hdec⟩ := w.H_decay F (by linarith) hD
  have hZ : Z (2 * q) = Zs q := by rw [Z_eq]; congr 1; ring
  have hV : ∀ x : Plane, x ≠ 0 → ‖x‖ ^ (-(2 * q)) = w.pot (‖x‖ ^ 2 / 1 ^ 2) := fun x hx => by
    rw [pure_pot hq (arg_pos one_pos hx), one_pow, div_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  refine ⟨IsRad.fn (w.H Q) 1, hrad.isPosDefRadial one_pos fun y hy => w.G_nonneg F hy,
    fun x hx => ?_, IsRad.fn_decay one_pos hD' (by linarith) hdec, fun p hp => ?_,
    fun ξ hξ hd => ?_, ?_, ?_⟩
  · rw [hV x hx]; exact w.H_le F (arg_pos one_pos hx)
  · have e : ‖triPoint 1 p‖ ^ 2 / 1 ^ 2 = ((hexNode p hp).val : ℝ) := by
      rw [norm_triPoint_sq, one_pow, one_mul, div_one]; rfl
    have h0 : triPoint 1 p ≠ 0 := by
      intro h
      rw [h, norm_zero, zero_pow two_ne_zero, zero_div] at e
      have h2 : (0 : ℝ) < (hexNode p hp).val := by exact_mod_cast (hexNode p hp).2.1
      linarith
    rw [hV _ h0]
    unfold IsRad.fn
    rw [e]
    exact w.H_node F _
  · obtain ⟨r, hr⟩ := dual_norm hd
    have hb := b_pos
    have hn := norm_pos_iff.mpr hξ
    have hr0 : r ≠ 0 := by
      rintro rfl
      have h0 : hexNat (0 : ℤ × ℤ) = 0 := by decide
      rw [h0, Nat.cast_zero] at hr
      exact absurd hr (by positivity)
    rw [hrad.fourier_fn one_pos, hr]
    have h1 : w.G Q (hexNat r) = 0 := w.G_node F (hexNode r hr0)
    rw [h1]; simp
  · have h1 := w.H_zero F (pure_Th0 hq).1
    rw [(pure_Th0 hq).2, pure_W hq] at h1
    unfold IsRad.fn
    rw [norm_zero, zero_pow two_ne_zero, zero_div, h1, hZ]
    ring
  · rw [hrad.fourier_fn one_pos, norm_zero, zero_pow two_ne_zero, mul_zero, w.G_zero F, pure_W hq,
      hZ]
    unfold OAI.SharpPlanar.b
    congr 1
    ring

end LJ.Gen
