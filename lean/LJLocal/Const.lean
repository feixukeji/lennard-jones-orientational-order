import LJLocal.Excess
import LJLocal.Polar
import LJ.LocalConst
import LJ.Num.Zeta

/-!
# The numbers (N3), (N4) of Section 7.3

Enclosures of `Z(6)`, `Z(12)`, hence of `a⁻⁶` and `e`, evaluated by the kernel, and the estimates
`v₃ ≤ 0.078572`, `M₂ ≤ 1.884`, `M₃ ≤ 0.8802`, `2|e| - (5 + 10 v₃ + M₃) ≥ 0.098`,
`∑ |h| ≤ 442`.
-/

open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat)

/-! ### Lattice sums -/

lemma le_of_mem {a : LJCheck.RB} {x : ℝ} (h : a.Mem x) (p : ℤ) (d : ℕ)
    (h1 : p * LJCheck.unit ≤ d * (a.mid - a.rad)) : (p : ℝ) ≤ d * x := by
  unfold LJCheck.RB.Mem at h
  have h2 := (abs_le.mp h).1
  have h3 : (p : ℝ) * 2 ^ 80 ≤ d * ((a.mid : ℝ) - a.rad) := by
    rw [← LJCheck.unit_cast]; exact_mod_cast h1
  have h4 := mul_le_mul_of_nonneg_left (show (a.mid : ℝ) - a.rad ≤ x * 2 ^ 80 by linarith)
    (Nat.cast_nonneg (α := ℝ) d)
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 ^ 80 by positivity)
  linarith

lemma ge_of_mem {a : LJCheck.RB} {x : ℝ} (h : a.Mem x) (p : ℤ) (d : ℕ)
    (h1 : d * (a.mid + a.rad) ≤ p * LJCheck.unit) : d * x ≤ (p : ℝ) := by
  unfold LJCheck.RB.Mem at h
  have h2 := (abs_le.mp h).2
  have h3 : d * ((a.mid : ℝ) + a.rad) ≤ (p : ℝ) * 2 ^ 80 := by
    rw [← LJCheck.unit_cast]; exact_mod_cast h1
  have h4 := mul_le_mul_of_nonneg_left (show x * 2 ^ 80 ≤ (a.mid : ℝ) + a.rad by linarith)
    (Nat.cast_nonneg (α := ℝ) d)
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 ^ 80 by positivity)
  linarith

lemma z6_bounds : 6.37588 ≤ zetaA2 6 ∧ zetaA2 6 ≤ 6.375883 := by
  have h := LJCheck.mem_zetaR (k := 3) (N := 80) (by norm_num) (by norm_num)
  rw [← zetaA2_six] at h
  have h1 := le_of_mem h 6375880 1000000 (by decide +kernel)
  have h2 := ge_of_mem h 6375883 1000000 (by decide +kernel)
  push_cast at h1 h2
  constructor <;> linarith

lemma z12_bounds : 6.0098139 ≤ zetaA2 12 ∧ zetaA2 12 ≤ 6.009814 := by
  have h := LJCheck.mem_zetaR (k := 6) (N := 12) (by norm_num) (by norm_num)
  rw [← zetaA2_twelve] at h
  have h1 := le_of_mem h 60098139 10000000 (by decide +kernel)
  have h2 := ge_of_mem h 60098140 10000000 (by decide +kernel)
  push_cast at h1 h2
  constructor <;> linarith

/-- `a⁻⁶`. -/
noncomputable def A6 : ℝ := (aLJ ^ 6)⁻¹

lemma A6_eq : A6 = zetaA2 6 / zetaA2 12 := by rw [A6, aLJ_pow_six, inv_div]

lemma A6_pos : 0 < A6 := inv_pos.mpr (pow_pos aLJ_pos 6)

lemma A6_bounds : 1.060911 ≤ A6 ∧ A6 ≤ 1.060912 := by
  obtain ⟨h1, h2⟩ := z6_bounds
  obtain ⟨h3, h4⟩ := z12_bounds
  rw [A6_eq]
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

lemma aLJ12_inv : (aLJ ^ 12)⁻¹ = A6 ^ 2 := by rw [A6, inv_pow, ← pow_mul]

/-- `-2e = a⁻⁶ Z(6)`. -/
lemma neg_two_eTri : -2 * eTri = A6 * zetaA2 6 := by
  have s6 := summable_hex_inv_pow (k := 6) (by norm_num)
  have s3 := summable_hex_inv_pow (k := 3) (by norm_num)
  have h : ∑' p : NZ, W (hexNat p.1) = A6 ^ 2 * zetaA2 12 - 2 * A6 * zetaA2 6 := by
    rw [zetaA2_twelve, zetaA2_six, ← tsum_mul_left, ← tsum_mul_left,
      ← (s6.mul_left _).tsum_sub (s3.mul_left _)]
    refine tsum_congr fun p => ?_
    rw [W_eq, aLJ12_inv, A6]
  have h12 := zetaA2_twelve_pos.ne'
  rw [eTri_eq, h, A6_eq]
  field_simp
  ring

lemma eTri_bounds : 6.76424 ≤ -2 * eTri ∧ -2 * eTri ≤ 6.764252 := by
  obtain ⟨h1, h2⟩ := z6_bounds
  obtain ⟨h3, h4⟩ := A6_bounds
  rw [neg_two_eTri]
  constructor
  · calc (6.76424 : ℝ) ≤ 1.060911 * 6.37588 := by norm_num
      _ ≤ _ := mul_le_mul h3 h1 (by norm_num) A6_pos.le
  · calc A6 * zetaA2 6 ≤ 1.060912 * 6.375883 :=
          mul_le_mul h4 h2 zetaA2_six_pos.le (by norm_num)
      _ ≤ _ := by norm_num

/-! ### `d₀ = a √(1 - τ₀)` -/

noncomputable def r0 : ℝ := Real.sqrt (49 / 50)

lemma r0_sq : r0 ^ 2 = 49 / 50 := Real.sq_sqrt (by norm_num)

lemma r0_bounds : 0.98994949 ≤ r0 ∧ r0 ≤ 0.9899495 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

noncomputable def d0 : ℝ := r0 * aLJ

lemma d0_pos : 0 < d0 := mul_pos (by linarith [r0_bounds.1]) aLJ_pos

lemma d0_sq : d0 ^ 2 = 49 / 50 * aLJ ^ 2 := by rw [d0, mul_pow, r0_sq]

lemma d0_le_iff {v : Plane} : d0 ≤ ‖v‖ ↔ 49 / 50 * aLJ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [← d0_sq]; exact (pow_le_pow_iff_left₀ d0_pos.le (norm_nonneg _) two_ne_zero).symm

/-! ### Values of `V` -/

lemma V_eq_sq (r : ℝ) : V r = (r ^ 6)⁻¹ ^ 2 - 2 * (r ^ 6)⁻¹ := by
  unfold V; rw [inv_pow, ← pow_mul]

lemma V_ge_neg_one (r : ℝ) : -1 ≤ V r := by
  rw [V_eq_sq]; nlinarith [sq_nonneg ((r ^ 6)⁻¹ - 1)]

lemma V_ge_neg_two (r : ℝ) : -(2 * (r ^ 6)⁻¹) ≤ V r := by
  rw [V_eq_sq]; nlinarith [sq_nonneg ((r ^ 6)⁻¹)]

/-- `r⁻⁶` in terms of `s ≤ r²/a²`. -/
lemma inv_six_le {r s : ℝ} (hs : 0 < s) (h : s * aLJ ^ 2 ≤ r ^ 2) : (r ^ 6)⁻¹ ≤ A6 / s ^ 3 := by
  have ha := aLJ_pos
  have h1 := pow_le_pow_left₀ (by positivity) h 3
  rw [← pow_mul, mul_pow, ← pow_mul] at h1
  have h2 := inv_anti₀ (by positivity) h1
  refine h2.trans (le_of_eq ?_)
  rw [A6, mul_inv]; field_simp

lemma abs_V_le_two {r : ℝ} (h : 298 / 100 * aLJ ^ 2 ≤ r ^ 2) : |V r| ≤ 2 * (r ^ 6)⁻¹ := by
  have h1 := inv_six_le (by norm_num) h
  have h2 := A6_bounds.2
  have h3 : (r ^ 6)⁻¹ ≤ 1 := h1.trans (by rw [div_le_one (by norm_num)]; norm_num; linarith)
  have h0 : 0 ≤ (r ^ 6)⁻¹ := inv_nonneg.mpr (by positivity)
  rw [V_eq_sq, abs_le]
  constructor <;> nlinarith

/-- (N3): `v₃ ≤ 0.078572`. -/
lemma V_third {r : ℝ} (h : 298 / 100 * aLJ ^ 2 ≤ r ^ 2) : -0.078572 ≤ V r := by
  have h1 := inv_six_le (by norm_num) h
  have h2 := A6_bounds.2
  have h3 : (r ^ 6)⁻¹ ≤ 0.0400895 := h1.trans (by
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
  have h0 : 0 ≤ (r ^ 6)⁻¹ := inv_nonneg.mpr (by positivity)
  rw [V_eq_sq]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ 2 - 0.0400895 - (r ^ 6)⁻¹ by linarith)]

/-! ### Tails -/

/-- The packing estimate in units of `a`. -/
lemma sum_inv_six_scaled {ι : Type*} {c t : ℝ} (hc : 1 ≤ c) (hct : c ^ 2 ≤ t) (S : Finset ι)
    (y : ι → Plane) (hS : Sep d0 y S) (z : Plane)
    (hz : ∀ i ∈ S, t * aLJ ^ 2 ≤ ‖y i - z‖ ^ 2) :
    ∑ i ∈ S, (‖y i - z‖ ^ 6)⁻¹ ≤ 2 * A6 / (49 / 50 * (c - r0 / 2) ^ 4) := by
  have ha := aLJ_pos
  obtain ⟨h1, h2⟩ := r0_bounds
  have h := sum_inv_six_le d0_pos (R := c * aLJ)
    (mul_le_mul_of_nonneg_right (by linarith) ha.le) S y hS z (fun i hi => by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hct (sq_nonneg _)).trans (hz i hi))
  refine h.trans (le_of_eq ?_)
  have hcr : 0 < c - r0 / 2 := by linarith
  have e : c * aLJ - d0 / 2 = aLJ * (c - r0 / 2) := by rw [d0]; ring
  rw [e, d0_sq, A6]
  field_simp

lemma tail_const {c M : ℝ} (hc : 1 ≤ c)
    (h : 4 * 1.060912 ≤ M * (49 / 50 * (c - 0.49497475) ^ 4)) :
    2 * (2 * A6 / (49 / 50 * (c - r0 / 2) ^ 4)) ≤ M := by
  obtain ⟨h1, h2⟩ := r0_bounds
  have h3 := A6_bounds.2
  have h4 : 0 < c - 0.49497475 := by linarith
  have h5 : (c - 0.49497475) ^ 4 ≤ (c - r0 / 2) ^ 4 :=
    pow_le_pow_left₀ h4.le (by linarith) 4
  have h6 : 0 < (c - 0.49497475) ^ 4 := by positivity
  have hM : 0 ≤ M := by
    by_contra hneg
    have : M * (49 / 50 * (c - 0.49497475) ^ 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (by positivity)
    linarith
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  have h7 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 49 / 50 by norm_num)) hM
  linarith

/-- (N3): `M₃ ≤ 0.8802`. -/
lemma tail_M3 {ι : Type*} (S : Finset ι) (y : ι → Plane) (hS : Sep d0 y S) (z : Plane)
    (hz : ∀ i ∈ S, 63 / 16 * aLJ ^ 2 ≤ ‖y i - z‖ ^ 2) :
    ∑ i ∈ S, 2 * (‖y i - z‖ ^ 6)⁻¹ ≤ 0.8802 := by
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_six_scaled (c := 1.9843134) (by norm_num)
    (by norm_num) S y hS z hz) two_pos.le).trans ?_
  exact tail_const (by norm_num) (by norm_num)

/-- (N3): `M₂ ≤ 1.884`. -/
lemma tail_M2 {ι : Type*} (S : Finset ι) (y : ι → Plane) (hS : Sep d0 y S) (z : Plane)
    (hz : ∀ i ∈ S, 298 / 100 * aLJ ^ 2 ≤ ‖y i - z‖ ^ 2) :
    ∑ i ∈ S, |V ‖y i - z‖| ≤ 1.884 := by
  refine (Finset.sum_le_sum fun i hi => abs_V_le_two (hz i hi)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_six_scaled (c := 1.7262676) (by norm_num)
    (by norm_num) S y hS z hz) two_pos.le).trans ?_
  exact tail_const (by norm_num) (by norm_num)

/-! ### (N4) -/

/-- `|h| ≤ h(0)`. -/
lemma abs_hf_le_zero (D : AuxData) (z : Plane) : |hf D z| ≤ -2 * eTri := by
  have h1 := psd_hf D ![1, 1] ![z, 0]
  have h2 := psd_hf D ![1, -1] ![z, 0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero,
    zero_sub, hf_neg, hf_zero] at h1 h2
  rw [abs_le]
  constructor <;> linarith

lemma Kw_le : Kw ≤ 3.7 := by
  have h1 : tau0 ≤ 3.7 := by
    unfold tau0 kappa
    have hb : 0.86 ≤ OAI.SharpPlanar.b := by
      refine le_of_sq_le_sq ?_ OAI.SharpPlanar.b_pos.le
      rw [OAI.SharpPlanar.b_sq]; norm_num
    rw [div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_d2]
  have h2 := pow_le_pow_left₀ tau0_pos.le h1 3
  have h3 : Pot.A * tau0 ^ 3 ≤ 4 * 3.7 ^ 3 :=
    mul_le_mul Pot.A_le h2 (pow_nonneg tau0_pos.le 3) (by norm_num)
  have h4 := Pot.B_le
  unfold Kw
  norm_num at h3 ⊢
  linarith

/-- `|h| ≤ 168 s⁻³` for `s ≥ 12`. -/
lemma main_far (D : LocalData) {s : ℝ} (hs : 12 ≤ s) : |D.main.f s| ≤ 168 / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  have h1 := D.decay s hs0.le
  have h2 := abs_VL_le_pow hs0
  have h3 : Kw * (2 / s ^ 3) ≤ 8 / s ^ 3 := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]; linarith [Kw_le]
  have h4 : 23400 * Real.exp (-(π * OAI.SharpPlanar.h) * s) ≤ 160 / s ^ 3 := by
    have hx : 1.25 * s ≤ π * OAI.SharpPlanar.h * s := by
      refine mul_le_mul_of_nonneg_right ?_ hs0.le
      have : OAI.SharpPlanar.h = 2 / 5 := rfl
      rw [this]; linarith [Real.pi_gt_d2]
    have h5 := Real.pow_div_factorial_le_exp (1.25 * s) (by positivity) 12
    have h6 := h5.trans (Real.exp_le_exp.mpr hx)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (by norm_num))
    have h7 := pow_le_pow_left₀ (by norm_num) hs 9
    have h8 := mul_le_mul_of_nonneg_right h7 (pow_nonneg hs0.le 3)
    have e : (1.25 * s) ^ 12 = 1.25 ^ 12 * (s ^ 9 * s ^ 3) := by rw [mul_pow]; ring
    have e2 : ((Nat.factorial 12 : ℕ) : ℝ) = 479001600 := by norm_num [Nat.factorial]
    rw [e, e2]
    have h9 : 0 < s ^ 3 := by positivity
    norm_num at h8 ⊢
    linarith
  have h5 := abs_sub_abs_le_abs_sub (D.main.f s) (VL s)
  have e : 168 / s ^ 3 = 8 / s ^ 3 + 160 / s ^ 3 := by ring
  rw [e]
  linarith

/-- (N4). -/
lemma sum_abs_hf_le (D : LocalData) {ι : Type*} (T : Finset ι) (y : ι → Plane)
    (hT : Sep d0 y T) (z : Plane) : ∑ k ∈ T, |hf D.toAuxData (z - y k)| ≤ 442 := by
  classical
  have ha := aLJ_pos
  obtain ⟨r1, r2⟩ := r0_bounds
  rw [← Finset.sum_filter_add_sum_filter_not T fun k => ‖y k - z‖ ≤ 3.4641017 * aLJ]
  set T1 := T.filter fun k => ‖y k - z‖ ≤ 3.4641017 * aLJ with hT1
  set T2 := T.filter fun k => ¬ ‖y k - z‖ ≤ 3.4641017 * aLJ with hT2
  have n1 : ∑ k ∈ T1, |hf D.toAuxData (z - y k)| ≤ 433 := by
    have h1 : ∑ k ∈ T1, |hf D.toAuxData (z - y k)| ≤ ∑ _k ∈ T1, 6.764252 :=
      Finset.sum_le_sum fun k _ => (abs_hf_le_zero _ _).trans eTri_bounds.2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := card_le_disc d0_pos (r := 3.4641017 * aLJ) (by positivity) T1 y
      (hT.mono (Finset.filter_subset _ _)) z (fun k hk => (Finset.mem_filter.mp hk).2)
    have e : 2 * (3.4641017 * aLJ) / d0 = 6.9282034 / r0 := by
      rw [d0]; field_simp; norm_num
    rw [e] at h2
    have h3 : 6.9282034 / r0 ≤ 6.99855 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h4 : (1 + 6.9282034 / r0) ^ 2 ≤ 7.99855 ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 := mul_le_mul_of_nonneg_right (h2.trans h4) (show (0 : ℝ) ≤ 6.764252 by norm_num)
    norm_num at h1 h5 ⊢
    linarith
  have n2 : ∑ k ∈ T2, |hf D.toAuxData (z - y k)| ≤ 9 := by
    have hfar : ∀ k ∈ T2, 12 * aLJ ^ 2 ≤ ‖y k - z‖ ^ 2 := by
      intro k hk
      have h1 := not_le.mp (Finset.mem_filter.mp hk).2
      have h2 := pow_le_pow_left₀ (by positivity) h1.le 2
      rw [mul_pow] at h2
      have : (0 : ℝ) ≤ aLJ ^ 2 := sq_nonneg _
      norm_num at h2 ⊢
      linarith
    have h1 : ∀ k ∈ T2, |hf D.toAuxData (z - y k)| ≤
        168 * aLJ ^ 6 * (‖y k - z‖ ^ 6)⁻¹ := by
      intro k hk
      unfold hf
      rw [norm_sub_rev]
      have h2 := main_far D (s := ‖y k - z‖ ^ 2 / aLJ ^ 2)
        (by rw [le_div_iff₀ (by positivity)]; exact hfar k hk)
      refine h2.trans (le_of_eq ?_)
      rw [div_pow, ← pow_mul, ← pow_mul]
      field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 := sum_inv_six_scaled (c := 3.4641) (t := 12) (by norm_num) (by norm_num) T2 y
      (hT.mono (Finset.filter_subset _ _)) z hfar
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have h3 : (2.969 : ℝ) ^ 4 ≤ (3.4641 - r0 / 2) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have e : 168 * aLJ ^ 6 * (2 * A6 / (49 / 50 * (3.4641 - r0 / 2) ^ 4)) =
        336 / (49 / 50 * (3.4641 - r0 / 2) ^ 4) := by
      have h0 : (3.4641 - r0 / 2) ≠ 0 := by linarith
      rw [A6]; field_simp; norm_num
    rw [e, div_le_iff₀ (by norm_num at h3 ⊢; linarith)]
    norm_num at h3 ⊢
    linarith
  linarith

/-! ### Angles between neighbours -/

lemma angle_of_dist {u v : Plane} {lo hi m c : ℝ} (hlo : 0 < lo) (hu1 : lo ≤ ‖u‖ ^ 2)
    (hu2 : ‖u‖ ^ 2 ≤ hi) (hv1 : lo ≤ ‖v‖ ^ 2) (hv2 : ‖v‖ ^ 2 ≤ hi) (hm : m ≤ ‖u - v‖ ^ 2)
    (hc1 : c ≤ 1) (h : (hi - lo) ^ 2 + 4 * lo * (2 * (1 - c) * hi) ≤ 4 * lo * m) :
    inner ℝ u v ≤ c * (‖u‖ * ‖v‖) := by
  have hin := norm_sub_sq_real u v
  set p := ‖u‖
  set q := ‖v‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hpq : 0 ≤ p * q := mul_nonneg hp hq
  have h1 : lo ≤ p * q := by
    refine le_of_sq_le_sq ?_ hpq
    rw [mul_pow, sq lo]; exact mul_le_mul hu1 hv1 hlo.le (by positivity)
  have h2 : p * q ≤ hi := by nlinarith [sq_nonneg (p - q)]
  have h3 : 4 * lo * (p - q) ^ 2 ≤ (hi - lo) ^ 2 := by
    have a1 : 4 * lo ≤ (p + q) ^ 2 := by nlinarith
    have a2 : (p + q) ^ 2 * (p - q) ^ 2 = (p ^ 2 - q ^ 2) ^ 2 := by ring
    have a3 : (p ^ 2 - q ^ 2) ^ 2 ≤ (hi - lo) ^ 2 := by
      rw [← sq_abs (p ^ 2 - q ^ 2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_le]; constructor <;> linarith
    have a4 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (p - q))
    linarith
  have h4 : 4 * lo * (2 * (1 - c) * (p * q)) ≤ 4 * lo * (2 * (1 - c) * hi) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) (by linarith)
  have h5 : (p - q) ^ 2 + 2 * (1 - c) * (p * q) ≤ m := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * lo by linarith)
    linarith
  nlinarith

lemma cos_first : 0.55 ≤ Real.cos (3 * π / 10) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := 3 * π / 10)
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  nlinarith

lemma cos_third : 0.8385 ≤ Real.cos (4 / 7) := by
  have h := (abs_le.mp (Real.cos_bound (x := 2 / 7) (by rw [abs_of_pos] <;> norm_num))).1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 7)] at h
  have h1 : 0.9588 ≤ Real.cos (2 / 7) := by norm_num at h ⊢; linarith
  have h2 := pow_le_pow_left₀ (by norm_num) h1 2
  have e : Real.cos (4 / 7) = 2 * Real.cos (2 / 7) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  rw [e]
  norm_num at h2 ⊢
  linarith

/-- Two points of the first shell, at distance `≥ d₀`, are seen under an angle `≥ 54°`. -/
lemma angle_first {u v : Plane} (hu1 : 49 / 50 * aLJ ^ 2 ≤ ‖u‖ ^ 2)
    (hu2 : ‖u‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) (hv1 : 49 / 50 * aLJ ^ 2 ≤ ‖v‖ ^ 2)
    (hv2 : ‖v‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) (hm : d0 ≤ ‖u - v‖) :
    inner ℝ u v ≤ Real.cos (3 * π / 10) * (‖u‖ * ‖v‖) := by
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  refine (angle_of_dist (c := 0.55) (by positivity) hu1 hu2 hv1 hv2 (d0_le_iff.mp hm)
    (by norm_num) ?_).trans (mul_le_mul_of_nonneg_right cos_first (by positivity))
  have : 0 < aLJ ^ 2 * aLJ ^ 2 := by positivity
  nlinarith

/-- Two points of the third shell, at distance `≥ d₀`, are seen under an angle `≥ 4/7`. -/
lemma angle_third {u v : Plane} (hu1 : 298 / 100 * aLJ ^ 2 ≤ ‖u‖ ^ 2)
    (hu2 : ‖u‖ ^ 2 ≤ 302 / 100 * aLJ ^ 2) (hv1 : 298 / 100 * aLJ ^ 2 ≤ ‖v‖ ^ 2)
    (hv2 : ‖v‖ ^ 2 ≤ 302 / 100 * aLJ ^ 2) (hm : d0 ≤ ‖u - v‖) :
    inner ℝ u v ≤ Real.cos (4 / 7) * (‖u‖ * ‖v‖) := by
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  refine (angle_of_dist (c := 0.8385) (by positivity) hu1 hu2 hv1 hv2 (d0_le_iff.mp hm)
    (by norm_num) ?_).trans (mul_le_mul_of_nonneg_right cos_third (by positivity))
  have : 0 < aLJ ^ 2 * aLJ ^ 2 := by positivity
  nlinarith

/-- At most six points of the first shell. -/
lemma card_first {ι : Type*} (T : Finset ι) (y : ι → Plane) (hT : Sep d0 y T) (z : Plane)
    (h1 : ∀ k ∈ T, 49 / 50 * aLJ ^ 2 ≤ ‖y k - z‖ ^ 2)
    (h2 : ∀ k ∈ T, ‖y k - z‖ ^ 2 ≤ 51 / 50 * aLJ ^ 2) : T.card ≤ 6 := by
  have hpi := Real.pi_pos
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  refine card_le_of_angle T (fun k => y k - z) (α := 3 * π / 10) (by linarith) (by norm_num)
    (by push_cast; linarith) (fun k hk h => ?_) (fun i hi j hj hij => ?_)
  · have := h1 k hk
    rw [h, norm_zero] at this
    norm_num at this
    linarith
  · refine angle_first (h1 i hi) (h2 i hi) (h1 j hj) (h2 j hj) ?_
    rw [sub_sub_sub_cancel_right]; exact hT i hi j hj hij

/-- At most ten points of the third shell. -/
lemma card_third {ι : Type*} (T : Finset ι) (y : ι → Plane) (hT : Sep d0 y T) (z : Plane)
    (h1 : ∀ k ∈ T, 298 / 100 * aLJ ^ 2 ≤ ‖y k - z‖ ^ 2)
    (h2 : ∀ k ∈ T, ‖y k - z‖ ^ 2 ≤ 302 / 100 * aLJ ^ 2) : T.card ≤ 10 := by
  have ha : 0 < aLJ ^ 2 := pow_pos aLJ_pos 2
  refine card_le_of_angle T (fun k => y k - z) (α := 4 / 7) (by linarith [Real.pi_gt_three])
    (by norm_num) (by push_cast; linarith [Real.pi_lt_d4]) (fun k hk h => ?_)
    (fun i hi j hj hij => ?_)
  · have := h1 k hk
    rw [h, norm_zero] at this
    norm_num at this
    linarith
  · refine angle_third (h1 i hi) (h2 i hi) (h1 j hj) (h2 j hj) ?_
    rw [sub_sub_sub_cancel_right]; exact hT i hi j hj hij

end LJ.Local
