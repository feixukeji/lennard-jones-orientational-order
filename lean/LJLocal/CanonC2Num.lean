import LJLocal.CanonC2

/-!
# Numerical bounds for `C₂`

`C₂(a) ≤ 150` and `C₂(ℓ) ≤ 2400` for `ℓ ≥ 0.88`.
-/

open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

lemma le_aLJ_sq : 0.98048 ≤ aLJ ^ 2 := by
  have ha := aLJ_pos
  have h1 : (aLJ ^ 2) ^ 3 * A6 = 1 := by
    rw [A6, ← pow_mul]; exact mul_inv_cancel₀ (pow_ne_zero _ ha.ne')
  by_contra h
  have h2 := pow_lt_pow_left₀ (not_le.mp h) (by positivity) (three_ne_zero)
  have h3 := A6_bounds.2
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (aLJ ^ 2) ^ 3 by positivity)
  rw [h1] at h4
  norm_num at h2 h4
  linarith

lemma aLJ_bounds : 0.99019 ≤ aLJ ∧ aLJ ≤ 0.990197 := by
  constructor
  · refine le_of_sq_le_sq ?_ aLJ_pos.le
    refine le_trans ?_ le_aLJ_sq; norm_num
  · refine le_of_sq_le_sq (aLJ_sq_le.trans ?_) (by norm_num)
    norm_num

lemma norm_triPoint_ge {ℓ : ℝ} (hℓ : 0 < ℓ) (p : NZ) : ℓ ≤ ‖triPoint ℓ p.1‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_triPoint_sq]
  exact le_mul_of_one_le_right (by positivity) (one_le_hexNat p)

/-- The crude bound for one lattice vector. -/
lemma M2_shell {ℓ : ℝ} (hℓ : 0.88 ≤ ℓ) (p : NZ) : M2 ‖triPoint ℓ p.1‖ ≤
    1.0001 * (156 * (ℓ ^ 14)⁻¹ * ((hexNat p.1 : ℝ) ^ 7)⁻¹ +
      84 * (ℓ ^ 8)⁻¹ * ((hexNat p.1 : ℝ) ^ 4)⁻¹) := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hN := one_le_hexNat p
  have hx := norm_triPoint_ge hℓ0 p
  set x := ‖triPoint ℓ p.1‖ with hxd
  have hx2 : x ^ 2 = ℓ ^ 2 * hexNat p.1 := norm_triPoint_sq ℓ p.1
  have hx0 : 0 < x := hℓ0.trans_le hx
  set q := x * (1 - 3e-6) with hq
  have hq0 : 0 < q := mul_pos hx0 (by norm_num)
  refine M2_le fun r hr _ => (curv_le hq0 ?_).trans ?_
  · refine le_trans ?_ hr
    rw [hq]
    have : 0.88 ≤ x := hℓ.trans hx
    norm_num at this ⊢; linarith
  have e14 : q ^ 14 = ℓ ^ 14 * (hexNat p.1 : ℝ) ^ 7 * (1 - 3e-6) ^ 14 := by
    rw [hq, mul_pow, show (14 : ℕ) = 2 * 7 from rfl, pow_mul x, hx2, mul_pow, ← pow_mul]
  have e8 : q ^ 8 = ℓ ^ 8 * (hexNat p.1 : ℝ) ^ 4 * (1 - 3e-6) ^ 8 := by
    rw [hq, mul_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul x, hx2, mul_pow, ← pow_mul]
  have c14 : ((1 - 3e-6 : ℝ) ^ 14)⁻¹ ≤ 1.0001 := by norm_num
  have c8 : ((1 - 3e-6 : ℝ) ^ 8)⁻¹ ≤ 1.0001 := by norm_num
  rw [e14, e8, mul_inv, mul_inv, mul_inv, mul_inv]
  have p1 : 0 ≤ 156 * ((ℓ ^ 14)⁻¹ * ((hexNat p.1 : ℝ) ^ 7)⁻¹) := by positivity
  have p2 : 0 ≤ 84 * ((ℓ ^ 8)⁻¹ * ((hexNat p.1 : ℝ) ^ 4)⁻¹) := by positivity
  have h1 := mul_le_mul_of_nonneg_left c14 p1
  have h2 := mul_le_mul_of_nonneg_left c8 p2
  linarith

lemma summable_M2 {ℓ : ℝ} (hℓ : 0.88 ≤ ℓ) : Summable fun p : NZ => M2 ‖triPoint ℓ p.1‖ :=
  Summable.of_nonneg_of_le (fun _ => M2_nonneg _) (M2_shell hℓ)
    ((((summable_hex_inv_pow (k := 7) (by norm_num)).mul_left _).add
      ((summable_hex_inv_pow (k := 4) (by norm_num)).mul_left _)).mul_left _)

/-- `C₂(ℓ) ≤ 2400`. -/
theorem C2_le {ℓ : ℝ} (hℓ : 0.88 ≤ ℓ) : C2 ℓ ≤ 2400 := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have s7 := summable_hex_inv_pow (k := 7) (by norm_num)
  have s4 := summable_hex_inv_pow (k := 4) (by norm_num)
  have s6 := summable_hex_inv_pow (k := 6) (by norm_num)
  have s3 := summable_hex_inv_pow (k := 3) (by norm_num)
  have h1 := (summable_M2 hℓ).tsum_le_tsum (M2_shell hℓ)
    (((s7.mul_left _).add (s4.mul_left _)).mul_left _)
  rw [tsum_mul_left, (s7.mul_left _).tsum_add (s4.mul_left _), tsum_mul_left, tsum_mul_left] at h1
  have h2 : ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 7)⁻¹ ≤ 6.009814 := by
    refine le_trans (s7.tsum_le_tsum (fun p => ?_) s6) (zetaA2_twelve ▸ z12_bounds.2)
    have := one_le_hexNat p
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this (by norm_num))
  have h3 : ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 4)⁻¹ ≤ 6.375883 := by
    refine le_trans (s4.tsum_le_tsum (fun p => ?_) s3) (zetaA2_six ▸ z6_bounds.2)
    have := one_le_hexNat p
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this (by norm_num))
  have h4 : (ℓ ^ 14)⁻¹ ≤ 6 := by
    refine (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hℓ 14)).trans ?_
    norm_num
  have h5 : (ℓ ^ 8)⁻¹ ≤ 2.79 := by
    refine (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hℓ 8)).trans ?_
    norm_num
  have h6 : 156 * (ℓ ^ 14)⁻¹ * ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 7)⁻¹ ≤ 156 * 6 * 6.009814 :=
    mul_le_mul (by linarith) h2 (tsum_nonneg fun _ => by positivity) (by norm_num)
  have h7 : 84 * (ℓ ^ 8)⁻¹ * ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 4)⁻¹ ≤ 84 * 2.79 * 6.375883 :=
    mul_le_mul (by linarith) h3 (tsum_nonneg fun _ => by positivity) (by norm_num)
  unfold C2
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h1 h6 h7 ⊢
  linarith

/-- The first shell at spacing `a`. -/
lemma M2_first : M2 aLJ ≤ 88.3 := by
  obtain ⟨h1, h2⟩ := aLJ_bounds
  refine M2_le fun r hr1 hr2 => ?_
  have r1 : (0.990187 : ℝ) ≤ r := by norm_num at h1 hr1 ⊢; linarith
  have r2 : r ≤ (0.9902 : ℝ) := by norm_num at h2 hr2 ⊢; linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) r1
  have a1 : (r ^ 14)⁻¹ ≤ 1.14806 := by
    refine (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) r1 14)).trans ?_
    norm_num
  have a2 : 1.0819 ≤ (r ^ 8)⁻¹ := by
    refine le_trans ?_ (inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le r2 8))
    norm_num
  have a3 : (r ^ 8)⁻¹ ≤ (r ^ 14)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hr0.le (r2.trans (by norm_num)) (by norm_num))
  norm_num at a1 a2
  unfold curv
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> norm_num <;> linarith

/-- `C₂(a) ≤ 150`. -/
theorem C2_a_le : C2 aLJ ≤ 150 := by
  classical
  obtain ⟨hb1, hb2⟩ := aLJ_bounds
  have hℓ : 0.88 ≤ aLJ := le_trans (by norm_num) hb1
  have s3 := summable_hex_inv_pow (k := 3) (by norm_num)
  have hs := summable_M2 hℓ
  have hsh : ∀ p : NZ, p ∈ shell1 ↔ hexNat p.1 = 1 := fun p => by
    rw [shell1, Finset.mem_subtype, firstShell_iff]
  have hfirst : ∀ p ∈ shell1, M2 ‖triPoint aLJ p.1‖ = M2 aLJ ∧ ((hexNat p.1 : ℝ) ^ 3)⁻¹ = 1 := by
    intro p hp
    have h1 : (hexNat p.1 : ℝ) = 1 := by exact_mod_cast (hsh p).mp hp
    refine ⟨?_, by rw [h1]; norm_num⟩
    rw [norm_triPoint aLJ_pos.le, h1, Real.sqrt_one, mul_one]
  have a14 : (aLJ ^ 14)⁻¹ ≤ 1.15 := by
    refine (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hb1 14)).trans ?_
    norm_num
  have a8 : (aLJ ^ 8)⁻¹ ≤ 1.083 := by
    refine (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hb1 8)).trans ?_
    norm_num
  have hrest : ∀ p : {p // p ∉ shell1},
      M2 ‖triPoint aLJ p.1.1‖ ≤ 32.6 * ((hexNat p.1.1 : ℝ) ^ 3)⁻¹ := by
    intro p
    refine (M2_shell hℓ p.1).trans ?_
    have h1 : 3 ≤ hexNat p.1.1 := by
      have h2 : hexNat p.1.1 ≠ 1 := fun h => p.2 ((hsh _).mpr h)
      have h3 : 0 < hexNat p.1.1 := OAI.SharpPlanar.hexNat_pos p.1.2
      have h4 : hexNat p.1.1 ≠ 2 := fun h => by
        have h5 := OAI.SharpPlanar.hexNat_residue p.1.1
        rw [h] at h5
        exact absurd h5 (by decide)
      omega
    have h2 : (3 : ℝ) ≤ hexNat p.1.1 := by exact_mod_cast h1
    set n : ℝ := (hexNat p.1.1 : ℝ)
    have hn : 0 < n := by linarith
    have h3 : (n ^ 7)⁻¹ ≤ 1 / 81 * (n ^ 3)⁻¹ := by
      rw [one_div, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 4)
        (show 0 ≤ n ^ 3 by positivity)
      linarith [show n ^ 4 * n ^ 3 = n ^ 7 by ring]
    have h4 : (n ^ 4)⁻¹ ≤ 1 / 3 * (n ^ 3)⁻¹ := by
      rw [one_div, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ n ^ 3 by positivity)
      linarith [show n * n ^ 3 = n ^ 4 by ring]
    have h5 : 156 * (aLJ ^ 14)⁻¹ * (n ^ 7)⁻¹ ≤ 156 * 1.15 * (1 / 81 * (n ^ 3)⁻¹) :=
      mul_le_mul (by linarith) h3 (by positivity) (by norm_num)
    have h6 : 84 * (aLJ ^ 8)⁻¹ * (n ^ 4)⁻¹ ≤ 84 * 1.083 * (1 / 3 * (n ^ 3)⁻¹) :=
      mul_le_mul (by linarith) h4 (by positivity) (by norm_num)
    have h7 : 0 < (n ^ 3)⁻¹ := by positivity
    norm_num at h5 h6 ⊢
    linarith
  have h1 := hs.sum_add_tsum_subtype_compl shell1
  have h2 := s3.sum_add_tsum_subtype_compl shell1
  rw [Finset.sum_congr rfl fun p hp => (hfirst p hp).1, Finset.sum_const, shell1_card] at h1
  rw [Finset.sum_congr rfl fun p hp => (hfirst p hp).2, Finset.sum_const, shell1_card,
    ← zetaA2_six] at h2
  have h3 := (hs.subtype _).tsum_le_tsum hrest ((s3.subtype _).mul_left 32.6)
  rw [tsum_mul_left] at h3
  have h4 := z6_bounds.2
  have h5 := M2_first
  unfold C2
  rw [div_le_iff₀ (by norm_num), ← h1]
  simp only [nsmul_eq_mul] at h2 ⊢
  push_cast at h2 ⊢
  change ∑' p : {p // p ∉ shell1}, M2 ‖triPoint aLJ p.1.1‖ ≤ _ at h3
  norm_num at h2 h3 h4 h5 ⊢
  linarith

end LJ.Local
