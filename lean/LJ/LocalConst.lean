import LJ.Num.Quant
import LJ.Unconditional
import LJ.Cert.Local

/-!
# The minorant with the explicit constants of Section 7.3

`LocalData` is an `AuxData` for `(12,6)` together with (N1), (N2) and a decay bound for `h`.
-/

open Set
open scoped Real

namespace LJ

open OAI.SharpPlanar (h h_pos X)

structure LocalData extends AuxData where
  /-- (N1) -/
  n1 : ∀ s : ℝ, 0 < s → s ≤ 4 - 1 / 16 → 1 / 50 ≤ |s - 1| → 1 / 50 ≤ |s - 3| →
    3497 / 1000000000 ≤ W s - main.f s
  /-- (N2) -/
  n2 : ∀ s : ℝ, |s - 1| ≤ 1 / 50 → 47 / 10 * (s - 1) ^ 2 ≤ W s - main.f s
  /-- `|h| ≤ |V_L| + 23400 e^{-πθs}` -/
  decay : ∀ s : ℝ, 0 ≤ s → |main.f s - VL s| ≤ 23400 * Real.exp (-(π * h) * s)

/-- `V - h = e^{-πθs} F₁`. -/
lemma W_sub_prof (x1 x2 : X) {s : ℝ} (hs : 0 < s) :
    W s - prof 1 (data1 x1) (data2 x2) s =
      Real.exp (-(π * h) * s) * LJCheck.Fs 0 x1 x2 0 s := by
  have he : Real.exp (-(π * h) * s) * Real.exp (π * h * s) = 1 := by
    rw [← Real.exp_add, show -(π * h) * s + π * h * s = 0 by ring, Real.exp_zero]
  rw [LJCheck.Fs_zero_direct x1 x2 hs]
  unfold prof T1 VS
  rw [mul_sub, ← mul_assoc, he]
  ring

theorem exists_localData : Nonempty LocalData := by
  obtain ⟨D, x1, x2, hsys, hf⟩ := auxData_explicit certificate
  have hl := LJCert.local_ok
  unfold LJCheck.localCheck at hl
  dsimp only at hl
  simp only [Bool.and_eq_true] at hl
  have ok := LJCheck.envOk_of_check LJCert.quadS LJCert.refS LJCert.quad_ok hl.1.1 hl.1.2
  have hx : LJCheck.Close (LJCheck.parseRef LJCert.refS) x1 x2 := by
    have hres := LJCert.res_ok
    unfold LJCheck.checkRes at hres
    dsimp only at hres
    simp only [Bool.and_eq_true, decide_eq_true_iff] at hres
    obtain ⟨⟨⟨_, hqr⟩, hr0⟩, hr1⟩ := hres
    obtain ⟨Ap, Am, hA⟩ :=
      LJCheck.blockOk_of_check LJCert.quadS LJCert.invS LJCert.quad_ok LJCert.block_ok
    exact LJCheck.close_of_checks ok (LJCheck.allUpto_spec hqr) hr0 hr1 hA hsys
  obtain ⟨h1, h2⟩ := LJCheck.localCore_sound ok hl.2 hx hsys
  have conv : ∀ {s t : ℝ}, 0 < s → t * Real.exp (π * h * s) ≤ LJCheck.Fs 0 x1 x2 0 s →
      t ≤ W s - D.main.f s := by
    intro s t hs ht
    rw [hf, W_sub_prof x1 x2 hs]
    have he : Real.exp (-(π * h) * s) * Real.exp (π * h * s) = 1 := by
      rw [← Real.exp_add, show -(π * h) * s + π * h * s = 0 by ring, Real.exp_zero]
    have := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-(π * h) * s)).le
    calc t = Real.exp (-(π * h) * s) * (t * Real.exp (π * h * s)) := by
          rw [mul_left_comm, he, mul_one]
      _ ≤ _ := this
  refine ⟨{ D with n1 := fun s hs hs4 a b => ?_, n2 := fun s hs => ?_, decay := fun s hs => ?_ }⟩
  · exact conv hs (h1 s hs hs4 a b)
  · have hs0 : 0 < s := by linarith [(abs_le.mp hs).1]
    exact conv hs0 (h2 s hs)
  · have e : D.main.f s - VL s =
        Real.exp (-(π * h) * s) * Hf (data1 x1) (data2 x2) s := by
      rw [hf]; unfold prof; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hH := LJCheck.abs_Hf_le (p := data1 x1) (p' := data2 x2) hs
    have n1 := (LJCheck.normOk1 ok).2
    have n2 := (LJCheck.normOk2 ok).2
    have v1 := LJCheck.Vbound (p := data1 x1) (co := (LJCheck.parseRef LJCert.refS).1) hx.1
    have v2 := LJCheck.Vbound (p := data2 x2) (co := (LJCheck.parseRef LJCert.refS).2) hx.2
    have b1 : LJCheck.Vval (data1 x1) (LJCheck.parseRef LJCert.refS).1 ≤ 6000 := by
      unfold LJCheck.Vval
      have e1 : |(data1 x1).C| = 1 / 2 := by
        have : (data1 x1).C = -1 / 2 := rfl
        rw [this, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num
      have e2 : |(data1 x1).c₀| + |(data1 x1).d₀| ≤ 10 := LJCheck.extras1 x1
      rw [e1]; linarith
    have b2 : LJCheck.Vval (data2 x2) (LJCheck.parseRef LJCert.refS).2 ≤ 6000 := by
      unfold LJCheck.Vval
      have e1 : |(data2 x2).C| = 1 / 2 := by
        have : (data2 x2).C = 1 / 2 := rfl
        rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have e2 : |(data2 x2).c₀| + |(data2 x2).d₀| ≤ 10 := LJCheck.extras2 x2
      rw [e1]; linarith
    have h3 := mul_le_mul_of_nonneg_right (v2.trans b2) (by norm_num : (0 : ℝ) ≤ 29 / 10)
    linarith [v1.trans b1]

end LJ
