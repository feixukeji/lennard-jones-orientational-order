import LJ.Mix.Family
import LJ.Gen.Rep

/-!
# Weights and integration by parts

A weight is a density `ρ` on `(0, ∞)` with `W(σ) = ∫_σ^∞ ρ(u) M(u) du > 0` for `σ > 0`.  For such a
weight the potential `v(s) = ∫ ρ(u) e^{-us} du` is the mixture `∫ W(σ) φ_σ(s) dσ` of the
one-parameter family.  This file contains the two integrations by parts, on `(0, κ]` and `(κ, ∞)`,
that are behind this formula and its analogue for the Fourier transforms.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node)

/-! ### Bounds for theta sums -/

section large

variable {t : ℝ} (ht : 36269 / 10000 ≤ t)

include ht

lemma Th_le {j : ℕ} (hj : j ≤ 2) : Th j t ≤ 7 * Real.exp (-t) := by
  rw [Th_eq_th hj (by linarith)]
  obtain ⟨-, -, a⟩ := LJCheck.rj_small ht hj
  unfold LJCheck.rj at a
  have := Real.exp_pos (-t)
  nlinarith

lemma Mt_ge_large : 6 * (t * Real.exp (-t)) ≤ Mt t := by
  obtain ⟨a, -, -⟩ := LJCheck.rj_small ht (j := 1) (by norm_num)
  unfold LJCheck.rj at a
  unfold Mt
  rw [Th_eq_th (by norm_num) (by linarith)]
  have h1 : 0 ≤ 6 * (t * Real.exp (-t)) := by
    have : 0 < t := by linarith
    positivity
  nlinarith

lemma Mt_le_large : Mt t ≤ 7 * (t * Real.exp (-t)) := by
  have h1 := mul_le_mul_of_nonneg_left (Th_le ht (j := 1) (by norm_num)) (by linarith : 0 ≤ t)
  unfold Mt; linarith

lemma inv_Mt_large : (Mt t)⁻¹ ≤ Real.exp t := by
  have h1 := Mt_ge_large ht
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-t)
  have h4 := Real.exp_pos t
  have h5 : Real.exp (-t) ≤ Mt t := by nlinarith
  rw [inv_le_iff_one_le_mul₀ (h3.trans_le h5)]
  calc 1 = Real.exp t * Real.exp (-t) := h2.symm
    _ ≤ Real.exp t * Mt t := mul_le_mul_of_nonneg_left h5 h4.le

lemma Mt'_le_large : |Mt' t| ≤ 3 * Mt t := by
  have t0 : 0 < t := by linarith
  have h1 := Mt_ge_large ht
  have h2 := Th_le ht (j := 1) (by norm_num)
  have h3 := Th_le ht (j := 2) le_rfl
  have h4 := Th_pos 1 t0
  have h5 := Th_pos 2 t0
  have h6 := Real.exp_pos (-t)
  have h7 := mul_le_mul_of_nonneg_left h3 t0.le
  have h8 := mul_pos t0 h5
  have h9 : Real.exp (-t) ≤ t * Real.exp (-t) := by nlinarith
  unfold Mt'
  rw [abs_le]; constructor <;> nlinarith

end large

lemma Mt_ge_small {τ : ℝ} (τ0 : 0 < τ) (hτ : τ ≤ kappa) : kappa / (3 * τ) ≤ Mt τ := by
  have h1 := Nt_ge (dual_arg τ0 hτ)
  have h2 : 0 < kappa / τ := div_pos kappa_pos τ0
  rw [Mt_dual τ0]
  calc kappa / (3 * τ) = kappa / τ * (1 / 3) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2.le

lemma inv_Mt_small {τ : ℝ} (τ0 : 0 < τ) (hτ : τ ≤ kappa) : (Mt τ)⁻¹ ≤ 3 := by
  have h1 := Mt_ge_small τ0 hτ
  have h2 : 1 / 3 ≤ kappa / (3 * τ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  rw [inv_le_iff_one_le_mul₀ (Mt_pos τ0)]; linarith

lemma Nt_le {t : ℝ} (ht : 36269 / 10000 ≤ t) : Nt t ≤ 1 := by
  rw [(Nt_eq (by linarith)).1]; exact (LJCheck.dual_bounds ht).2.1

lemma Nt'_bound : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 36269 / 10000 ≤ t → |t ^ 2 * Nt' t| ≤ C ∧ |t * Nt' t| ≤ C := by
  obtain ⟨E, hE, he⟩ := exp_le_decay (c := 1) one_pos 3
  refine ⟨21 * E, by positivity, fun t ht => ?_⟩
  have t0 : 0 < t := by linarith
  have h1 := Th_le ht (j := 1) (by norm_num)
  have h2 := Th_le ht (j := 2) le_rfl
  have h3 := Th_pos 1 t0
  have h4 := Th_pos 2 t0
  have h5 := he t t0.le
  rw [neg_one_mul, le_div_iff₀ (by positivity)] at h5
  have h6 := Real.exp_pos (-t)
  have h7 : |Nt' t| ≤ 7 * Real.exp (-t) * (t + 2) := by
    unfold Nt'
    have a1 := mul_le_mul_of_nonneg_left h2 t0.le
    have a2 := mul_pos t0 h4
    have a3 := mul_pos t0 h6
    rw [abs_le]; constructor <;> nlinarith
  have h8 : t ^ 2 * |Nt' t| ≤ 21 * E := by
    calc t ^ 2 * |Nt' t| ≤ t ^ 2 * (7 * Real.exp (-t) * (t + 2)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 7 * (Real.exp (-t) * (t ^ 2 * (t + 2))) := by ring
      _ ≤ 7 * (Real.exp (-t) * (3 * (1 + t) ^ 3)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h6.le) (by norm_num)
          nlinarith [pow_pos t0 2, pow_pos t0 3]
      _ ≤ _ := by linarith
  constructor
  · rw [abs_mul, abs_of_nonneg (by positivity)]; exact h8
  · rw [abs_mul, abs_of_pos t0]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h8
    nlinarith

lemma alpha_eq {τ : ℝ} (τ0 : 0 < τ) (hN : Nt (kappa ^ 2 / τ) ≠ 0) : Mt' τ / Mt τ ^ 2 =
    -(Nt (kappa ^ 2 / τ) + kappa ^ 2 / τ * Nt' (kappa ^ 2 / τ)) /
      (kappa * Nt (kappa ^ 2 / τ) ^ 2) := by
  have hk := kappa_pos.ne'
  have ht := τ0.ne'
  rw [Mt'_dual τ0, Mt_dual τ0]
  field_simp

lemma phih_eq {τ : ℝ} (τ0 : 0 < τ) (hN : Nt (kappa ^ 2 / τ) ≠ 0) (y : ℝ) : phih τ y =
    ((kappa ^ 2 / τ) ^ 2 * Nt' (kappa ^ 2 / τ) + (kappa ^ 2 / τ) ^ 2 * y * Nt (kappa ^ 2 / τ)) /
      (kappa ^ 2 * Nt (kappa ^ 2 / τ) ^ 2) * Real.exp (-(kappa ^ 2 / τ) * y) := by
  have hk := kappa_pos.ne'
  have ht := τ0.ne'
  unfold phih eg
  rw [alpha_eq τ0 hN, Mt_dual τ0]
  congr 1
  generalize Nt (kappa ^ 2 / τ) = n at *
  generalize Nt' (kappa ^ 2 / τ) = n' at *
  field_simp
  ring

lemma phi_bound_small : ∃ C, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ kappa → ∀ s, 0 ≤ s →
    |phi τ s| ≤ C * (1 + s) := by
  obtain ⟨C, hC, hb⟩ := Nt'_bound
  refine ⟨3 + 9 * (1 + C), by positivity, fun τ τ0 hτ s hs => ?_⟩
  have ht := dual_arg τ0 hτ
  have hN := Nt_ge ht
  have hN1 := Nt_le ht
  have hk : 1 ≤ kappa := by linarith [kappa_large]
  have h1 := (hb _ ht).2
  have h2 : |Mt' τ / Mt τ ^ 2| ≤ 9 * (1 + C) := by
    rw [alpha_eq τ0 (by linarith), abs_div, abs_neg, abs_of_pos (by positivity : 0 < kappa *
      Nt (kappa ^ 2 / τ) ^ 2), div_le_iff₀ (by positivity)]
    have h3 : |Nt (kappa ^ 2 / τ) + kappa ^ 2 / τ * Nt' (kappa ^ 2 / τ)| ≤ 1 + C := by
      refine (abs_add_le _ _).trans (add_le_add ?_ h1)
      rw [abs_of_nonneg (by linarith)]; exact hN1
    have h4 : 1 ≤ 9 * (kappa * Nt (kappa ^ 2 / τ) ^ 2) := by
      have : 1 / 9 ≤ Nt (kappa ^ 2 / τ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h5 := inv_Mt_small τ0 hτ
  have h6 := Mt_pos τ0
  have h7 : Real.exp (-τ * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  unfold phi ef
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) h7).trans ((abs_add_le _ _).trans ?_)
  rw [abs_neg, abs_mul, abs_neg, abs_of_nonneg hs, one_div, abs_of_pos (inv_pos.mpr h6)]
  nlinarith [mul_le_mul_of_nonneg_right h5 hs]

lemma phih_bound_small {y : ℝ} (hy : 0 ≤ y) : ∃ C, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ kappa →
    |phih τ y| ≤ C := by
  obtain ⟨C, hC, hb⟩ := Nt'_bound
  refine ⟨9 * (C + 2 / y), by positivity, fun τ τ0 hτ => ?_⟩
  have ht := dual_arg τ0 hτ
  have hN := Nt_ge ht
  have hN1 := Nt_le ht
  have hk : 1 ≤ kappa ^ 2 := by nlinarith [kappa_large]
  have h1 := (hb _ ht).1
  set t := kappa ^ 2 / τ with htd
  have t0 : 0 < t := by linarith
  have h2 : t ^ 2 * y * Real.exp (-t * y) ≤ 2 / y := by
    rcases hy.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [le_div_iff₀ h]
      have h3 := Real.pow_div_factorial_le_exp (t * y) (by positivity) 2
      have h4 : Real.exp (t * y) * Real.exp (-t * y) = 1 := by rw [← Real.exp_add]; simp
      have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-t * y)).le
      rw [h4] at h5
      have e : t ^ 2 * y * Real.exp (-t * y) * y =
          2 * ((t * y) ^ 2 / (Nat.factorial 2 : ℕ) * Real.exp (-t * y)) := by
        norm_num [Nat.factorial]; ring
      rw [e]; linarith
  have h6 : Real.exp (-t * y) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have h7 := Real.exp_pos (-t * y)
  have h8 : |t ^ 2 * Nt' t + t ^ 2 * y * Nt t| * Real.exp (-t * y) ≤ C + 2 / y := by
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) h7.le).trans ?_
    rw [add_mul]
    refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h6).trans h1) ?_
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ h2
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hN1) h7.le
  have h9 : 1 ≤ 9 * (kappa ^ 2 * Nt t ^ 2) := by
    have : 1 / 9 ≤ Nt t ^ 2 := by nlinarith
    nlinarith
  rw [phih_eq τ0 (by linarith), ← htd, abs_mul, abs_of_pos h7, abs_div,
    abs_of_pos (by positivity : 0 < kappa ^ 2 * Nt t ^ 2), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have h10 : 0 ≤ C + 2 / y := by positivity
  nlinarith

/-- Jacobi's identity for the triangular lattice. -/
lemma Th0_dual {u : ℝ} (hu : 0 < u) : 1 + Th 0 u = kappa / u * (1 + Th 0 (kappa ^ 2 / u)) := by
  have ht : 0 < kappa ^ 2 / u := div_pos (pow_pos kappa_pos 2) hu
  have h := (expPair 1 0 hu).hex_poisson one_pos
  simp only [one_mul, inv_one, div_one] at h
  have h00 : hexNat (0 : ℤ × ℤ) = 0 := by decide
  have s1 : Summable fun p : ℤ × ℤ => Real.exp (-u * hexNat p) := by
    have h1 := (summable_Th 0 hu)
    simp only [pow_zero, one_mul] at h1
    refine (Finset.summable_compl_iff {(0 : ℤ × ℤ)}).mp ?_
    refine (Equiv.summable_iff (Equiv.subtypeEquivRight fun p => by simp)).mp h1
  have key : ∀ {σ : ℝ} (_ : 0 < σ), ∑' p : ℤ × ℤ, Real.exp (-σ * hexNat p) = 1 + Th 0 σ := by
    intro σ hσ
    have h1 := (summable_Th 0 hσ)
    simp only [pow_zero, one_mul] at h1
    have s2 : Summable fun p : ℤ × ℤ => Real.exp (-σ * hexNat p) := by
      refine (Finset.summable_compl_iff {(0 : ℤ × ℤ)}).mp ?_
      exact (Equiv.summable_iff (Equiv.subtypeEquivRight fun p => by simp)).mp h1
    rw [tsum_split s2, h00]
    unfold Th
    simp
  have e1 : ∀ p : ℤ × ℤ, (expPair 1 0 hu).f (hexNat p) = Real.exp (-u * hexNat p) := fun p => by
    change ef u 1 0 (hexNat p) = _
    unfold ef; ring
  have e2 : ∀ p : ℤ × ℤ, (expPair 1 0 hu).g (hexNat p) =
      kappa / u * Real.exp (-(kappa ^ 2 / u) * hexNat p) := fun p => by
    change eg u 1 0 (hexNat p) = _
    unfold eg; ring
  simp only [e1, e2] at h
  rw [tsum_mul_left, key hu, key ht] at h
  exact h

/-! ### Limits at zero -/

lemma tendsto_dual : Tendsto (fun σ : ℝ => kappa ^ 2 / σ) (𝓝[>] 0) atTop := by
  have := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  simpa only [div_eq_mul_inv] using this.const_mul_atTop (pow_pos kappa_pos 2)

lemma tendsto_Th {j : ℕ} (hj : j ≤ 2) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Th j t) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul 7
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have := Th_pos j ht
    positivity
  · filter_upwards [eventually_ge_atTop (36269 / 10000)] with t ht
    have t0 : 0 < t := by linarith
    have := mul_le_mul_of_nonneg_left (Th_le ht hj) (pow_pos t0 k).le
    linarith

lemma tendsto_Nt : Tendsto Nt atTop (𝓝 1) := by
  have h1 := (tendsto_Th (j := 0) (by norm_num) 0).const_add 1
  have h2 := h1.sub (tendsto_Th (j := 1) (by norm_num) 1)
  simp only [pow_zero, one_mul, pow_one, add_zero, sub_zero] at h2
  exact h2

lemma tendsto_inv_Mt : Tendsto (fun σ : ℝ => 1 / Mt σ) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun σ : ℝ => 3 / kappa * σ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun σ : ℝ => 3 / kappa * σ) (𝓝 0) (𝓝 (3 / kappa * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (one_div_pos.mpr (Mt_pos hσ)).le
  · filter_upwards [Ioc_mem_nhdsGT kappa_pos] with σ hσ
    have h2 := Mt_ge_small hσ.1 hσ.2
    have hk := kappa_pos
    have hs := hσ.1
    rw [div_le_iff₀ (Mt_pos hσ.1)]
    calc 1 = 3 / kappa * σ * (kappa / (3 * σ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Weights -/

/-- A density `ρ` on `(0, ∞)` with positive tails `∫_σ^∞ ρ M`. -/
structure Weight where
  rho : ℝ → ℝ
  cont : ContinuousOn rho (Ioi 0)
  int_exp : ∀ s, 0 < s → IntegrableOn (fun u => rho u * Real.exp (-u * s)) (Ioi 0)
  int_M : IntegrableOn (fun u => rho u * Mt u) (Ioi 0)
  pos : ∀ σ, 0 < σ → 0 < ∫ u in Ioi σ, rho u * Mt u

namespace Weight

variable (w : Weight)

/-- `W(σ) = ∫_σ^∞ ρ M`. -/
noncomputable def W (σ : ℝ) : ℝ := ∫ u in Ioi σ, w.rho u * Mt u

lemma contM : ContinuousOn (fun u => w.rho u * Mt u) (Ioi 0) :=
  w.cont.mul fun u hu => (hasDerivAt_Mt hu).continuousAt.continuousWithinAt

lemma W_split {σ : ℝ} (hσ : 0 ≤ σ) : w.W σ = w.W 0 - ∫ u in (0 : ℝ)..σ, w.rho u * Mt u := by
  unfold W
  rw [intervalIntegral.integral_of_le hσ, eq_sub_iff_add_eq, add_comm,
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (w.int_M.mono_set Ioc_subset_Ioi_self) (w.int_M.mono_set (Ioi_subset_Ioi hσ)),
    Ioc_union_Ioi_eq_Ioi hσ]

lemma W_deriv {σ : ℝ} (hσ : 0 < σ) : HasDerivAt w.W (-(w.rho σ * Mt σ)) σ := by
  have hi : IntervalIntegrable (fun u => w.rho u * Mt u) volume 0 σ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le).mpr
      (w.int_M.mono_set Ioc_subset_Ioi_self)
  have h1 := intervalIntegral.integral_hasDerivAt_right hi
    (w.contM.stronglyMeasurableAtFilter isOpen_Ioi σ hσ) (w.contM.continuousAt (Ioi_mem_nhds hσ))
  refine (h1.const_sub (w.W 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with x hx
  exact w.W_split (le_of_lt hx)

lemma W_cont : ContinuousOn w.W (Ioi 0) := fun _ hσ =>
  (w.W_deriv hσ).continuousAt.continuousWithinAt

lemma W_tendsto : Tendsto w.W (𝓝[>] 0) (𝓝 (w.W 0)) := by
  have hi : IntegrableOn (fun u => w.rho u * Mt u) (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact w.int_M.mono_set Ioc_subset_Ioi_self
  have h1 := intervalIntegral.continuousOn_primitive_interval hi 0 left_mem_uIcc
  have h2 : Tendsto (fun x => ∫ t in (0 : ℝ)..x, w.rho t * Mt t) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun x => ∫ t in (0 : ℝ)..x, w.rho t * Mt t) (𝓝[uIcc 0 1] 0)
        (𝓝 (∫ t in (0 : ℝ)..0, w.rho t * Mt t)) := h1
    rw [intervalIntegral.integral_same, uIcc_of_le zero_le_one] at h3
    refine h3.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have h4 := h2.const_sub (w.W 0)
  rw [sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (w.W_split (le_of_lt hx)).symm

lemma W_nonneg : 0 ≤ w.W 0 := by
  refine ge_of_tendsto w.W_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (w.pos x hx).le

lemma W_bound {σ : ℝ} (hσ : 0 ≤ σ) : |w.W σ| ≤ ∫ u in Ioi (0 : ℝ), |w.rho u * Mt u| := by
  refine (norm_integral_le_integral_norm (fun u => w.rho u * Mt u)).trans ?_
  exact setIntegral_mono_set w.int_M.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (Ioi_subset_Ioi hσ))

lemma int_lin {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun u => w.rho u * (u * Real.exp (-δ * u))) (Ioi 0) := by
  refine Integrable.mono' ((w.int_exp (δ / 2) (half_pos hδ)).norm.const_mul (2 / δ)) ?_ ?_
  · exact (w.cont.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu
    rw [norm_mul, norm_mul (w.rho u), ← mul_assoc, mul_comm (2 / δ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := Real.add_one_le_exp (δ / 2 * u)
    have h2 : u ≤ 2 / δ * Real.exp (δ / 2 * u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma W_decay {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C, 0 ≤ C ∧ ∀ σ, kappa ≤ σ →
    |w.W σ| ≤ C * Real.exp (-(1 - ε) * σ) := by
  have hi : IntegrableOn (fun u => ‖w.rho u * (u * Real.exp (-ε * u))‖) (Ioi 0) :=
    (w.int_lin hε).norm
  refine ⟨7 * ∫ u in Ioi (0 : ℝ), ‖w.rho u * (u * Real.exp (-ε * u))‖,
    mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _), fun σ hσ => ?_⟩
  have hk := kappa_large
  have hs : Ioi σ ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
  refine (norm_integral_le_integral_norm (fun u => w.rho u * Mt u)).trans ?_
  have h1 : ∫ u in Ioi σ, ‖w.rho u * Mt u‖ ≤
      ∫ u in Ioi σ, (7 * Real.exp (-(1 - ε) * σ)) * ‖w.rho u * (u * Real.exp (-ε * u))‖ := by
    refine setIntegral_mono_on (w.int_M.mono_set hs).norm ((hi.mono_set hs).const_mul _)
      measurableSet_Ioi fun u hu => ?_
    have hu1 : σ < u := hu
    have hu0 : 0 < u := by linarith
    have h2 := Mt_le_large (t := u) (by linarith)
    have h3 : Real.exp (-u) = Real.exp (-(1 - ε) * u) * Real.exp (-ε * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(1 - ε) * u) ≤ Real.exp (-(1 - ε) * σ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [norm_mul, norm_mul (w.rho u), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (Mt_pos hu0).le, Real.norm_of_nonneg (by positivity)]
    refine h2.trans ?_
    rw [h3]
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 7 * (u * Real.exp (-ε * u)))
    linarith
  refine h1.trans ?_
  rw [integral_const_mul, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Real.exp_pos _).le
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hs)

lemma aesm_deriv {K K' : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hK : ∀ σ ∈ S, HasDerivAt K (K' σ) σ) : AEStronglyMeasurable K' (volume.restrict S) := by
  refine (stronglyMeasurable_deriv K).aestronglyMeasurable.congr ?_
  exact (ae_restrict_iff' hS).mpr (Eventually.of_forall fun σ hσ => (hK σ hσ).deriv)

variable {K K' : ℝ → ℝ} (hK : ∀ σ, 0 < σ → HasDerivAt K (K' σ) σ)

include hK

lemma prod_deriv {σ : ℝ} (hσ : 0 < σ) : HasDerivAt (fun σ => w.W σ * K σ)
    (w.W σ * K' σ - w.rho σ * Mt σ * K σ) σ :=
  ((w.W_deriv hσ).mul (hK σ hσ)).congr_deriv (by ring)

/-- Integration by parts on `(0, κ]`. -/
lemma ibp_left {k0 C : ℝ} (hl : Tendsto K (𝓝[>] 0) (𝓝 k0))
    (hb : ∀ σ, 0 < σ → σ ≤ kappa → |K σ| ≤ C ∧ |K' σ| ≤ C) :
    IntegrableOn (fun σ => w.W σ * K' σ) (Ioc 0 kappa) ∧
    IntegrableOn (fun σ => w.rho σ * Mt σ * K σ) (Ioc 0 kappa) ∧
    ∫ σ in Ioc 0 kappa, w.W σ * K' σ = w.W kappa * K kappa - w.W 0 * k0 +
      ∫ σ in Ioc 0 kappa, w.rho σ * Mt σ * K σ := by
  have hs : Ioc 0 kappa ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hKc : ContinuousOn K (Ioi 0) := fun σ hσ => (hK σ hσ).continuousAt.continuousWithinAt
  have i1 : IntegrableOn (fun σ => w.W σ * K' σ) (Ioc 0 kappa) := by
    refine Integrable.mono' (g := fun _ => (∫ u in Ioi (0 : ℝ), |w.rho u * Mt u|) * C)
      (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
    · exact ((w.W_cont.mono hs).aestronglyMeasurable measurableSet_Ioc).mul
        (aesm_deriv measurableSet_Ioc fun σ hσ => hK σ hσ.1)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun σ hσ => ?_)
      rw [norm_mul]
      exact mul_le_mul (w.W_bound hσ.1.le) (hb σ hσ.1 hσ.2).2 (norm_nonneg _)
        (integral_nonneg fun _ => abs_nonneg _)
  have i2 : IntegrableOn (fun σ => w.rho σ * Mt σ * K σ) (Ioc 0 kappa) := by
    refine Integrable.mono' ((w.int_M.mono_set hs).norm.mul_const C) ?_ ?_
    · exact ((w.contM.mul hKc).mono hs).aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun σ hσ => ?_)
      rw [norm_mul (w.rho σ * Mt σ)]
      exact mul_le_mul_of_nonneg_left (hb σ hσ.1 hσ.2).1 (norm_nonneg _)
  refine ⟨i1, i2, ?_⟩
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto kappa_pos
    (fun σ hσ => w.prod_deriv hK hσ.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le kappa_pos.le).mpr (i1.sub i2))
    (w.W_tendsto.mul hl)
    ((w.prod_deriv hK kappa_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le kappa_pos.le, integral_sub i1 i2] at key
  linarith

/-- Integration by parts on `(κ, ∞)`. -/
lemma ibp_right {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : ∀ σ, kappa < σ → |K σ| ≤ C * Real.exp ((1 - δ) * σ) ∧
      |K' σ| ≤ C * Real.exp ((1 - δ) * σ)) :
    IntegrableOn (fun σ => w.W σ * K' σ) (Ioi kappa) ∧
    IntegrableOn (fun σ => w.rho σ * Mt σ * K σ) (Ioi kappa) ∧
    ∫ σ in Ioi kappa, w.W σ * K' σ = -(w.W kappa * K kappa) +
      ∫ σ in Ioi kappa, w.rho σ * Mt σ * K σ := by
  have hs : Ioi kappa ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi kappa_pos.le
  have hKc : ContinuousOn K (Ioi 0) := fun σ hσ => (hK σ hσ).continuousAt.continuousWithinAt
  obtain ⟨D, hD, hW⟩ := w.W_decay (half_pos hδ) (by linarith)
  have hprod : ∀ σ, kappa ≤ σ → ∀ x : ℝ, |x| ≤ C * Real.exp ((1 - δ) * σ) →
      |w.W σ * x| ≤ D * C * Real.exp (-(δ / 2) * σ) := by
    intro σ hσ x hx
    rw [abs_mul]
    refine (mul_le_mul (hW σ hσ) hx (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have i1 : IntegrableOn (fun σ => w.W σ * K' σ) (Ioi kappa) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi kappa (half_pos hδ)).const_mul (D * C)) ?_ ?_
    · exact ((w.W_cont.mono hs).aestronglyMeasurable measurableSet_Ioi).mul
        (aesm_deriv measurableSet_Ioi fun σ hσ => hK σ (hs hσ))
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ =>
        hprod σ (le_of_lt hσ) _ (hb σ hσ).2)
  have i2 : IntegrableOn (fun σ => w.rho σ * Mt σ * K σ) (Ioi kappa) := by
    refine Integrable.mono' (((w.int_lin hδ).mono_set hs).norm.const_mul (7 * C)) ?_ ?_
    · exact ((w.contM.mul hKc).mono hs).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      have hσ1 : kappa ≤ σ := le_of_lt hσ
      have hσ0 : 0 < σ := hs hσ
      have h2 := Mt_le_large (kappa_large.trans hσ1)
      rw [mul_assoc, norm_mul, norm_mul (w.rho σ), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul, Real.norm_of_nonneg (Mt_pos hσ0).le, Real.norm_eq_abs (K σ),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ σ * Real.exp (-δ * σ))]
      refine (mul_le_mul h2 (hb σ hσ).1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [show Real.exp (-δ * σ) = Real.exp (-σ) * Real.exp ((1 - δ) * σ) by
        rw [← Real.exp_add]; congr 1; ring]
      ring
  refine ⟨i1, i2, ?_⟩
  have hlim : Tendsto (fun σ => w.W σ * K σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ => D * C * Real.exp (-(δ / 2) * σ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun σ : ℝ => -(δ / 2) * σ) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have := (Real.tendsto_exp_atBot.comp h2).const_mul (D * C)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop kappa] with σ hσ
    exact hprod σ hσ.le _ (hb σ hσ).1
  have key := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun σ hσ => w.prod_deriv hK (kappa_pos.trans_le hσ)) (i1.sub i2) hlim
  rw [integral_sub i1 i2] at key
  linarith

end Weight

end LJ
