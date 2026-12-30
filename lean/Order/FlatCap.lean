import Order.ShieldLine

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem flat_cap : ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧
    ∀ N : ℝ, 1 ≤ N → ∀ {f : ℝ → ℝ} {d e D : ℝ}, Line f d e →
      0 < D → |d| ≤ 3*D → |e| ≤ 9*D^2 →
      let A := K*(1+log N)^m*D
      ∃ b c, Line (fun t => 1-step01 (f t)) b c ∧
        |b| ≤ A*(step01 (f 0)+N⁻¹) ∧ |c| ≤ A^2*(step01 (f 0)+N⁻¹) := by
  obtain ⟨K₁,m,h₁,first⟩ := flat_step 1
  obtain ⟨K₂,n,_,second⟩ := flat_step 2
  let K := max K₁ K₂
  have hk : 1 ≤ K := h₁.trans (le_max_left _ _)
  refine ⟨6*K,m+n,by linarith only [hk],?_⟩
  intro N hn f d e D line hD hd he A
  let R := K*(1+log N)^(m+n)
  let M := step01 (f 0)+N⁻¹
  have hp := zero_lt_one.trans_le hn
  have hm : 0 ≤ M := add_nonneg (step_unit _).1 (by positivity)
  have base : 1 ≤ 1+log N := le_add_of_nonneg_right (log_nonneg hn)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ base)
  have grow {L : ℝ} {k : ℕ} (hL : L ≤ K) (h : k ≤ m+n) :
      L*(1+log N)^k*M ≤ R*M :=
    mul_le_mul_of_nonneg_right (mul_le_mul hL (pow_le_pow_right₀ base h)
      (pow_nonneg (zero_le_one.trans base) _) (zero_le_one.trans hk)) hm
  have p : |deriv step01 (f 0)| ≤ R*M := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (first N hn (f 0)).trans (grow (le_max_left _ _) (Nat.le_add_right _ _))
  have q : |deriv (deriv step01) (f 0)| ≤ R*M := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (second N hn (f 0)).trans (grow (le_max_right _ _) (Nat.le_add_left _ _))
  have sm : ContDiff ℝ 2 step01 := by rw [step_eq]; exact Real.smoothTransition.contDiff
  refine ⟨_,_,(Line.const 1).sub (line.comp sm),?_,?_⟩
  · rw [zero_sub,abs_neg,abs_mul]
    refine (mul_le_mul p hd (abs_nonneg _) ((abs_nonneg _).trans p)).trans ?_
    rw [show A = 6*R*D by unfold A R; ring]
    change R*M*(3*D) ≤ 6*R*D*M
    linarith only [mul_nonneg ((abs_nonneg _).trans p) hD.le]
  rw [zero_sub,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d)]
  have d2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at d2
  refine (add_le_add (mul_le_mul q d2 (sq_nonneg _) ((abs_nonneg _).trans q))
    (mul_le_mul p he (abs_nonneg _) ((abs_nonneg _).trans p))).trans ?_
  rw [show A = 6*R*D by unfold A R; ring]
  change R*M*(3*D)^2 + R*M*(9*D^2) ≤ (6*R*D)^2*M
  have scale := mul_le_mul_of_nonneg_right (show 18*R ≤ 36*R^2 by nlinarith only [hr])
    (mul_nonneg (sq_nonneg D) hm)
  linarith only [scale]

end Orient.Vib.Mod
