import LJ.Num.TauFar

/-! Bounds for the coefficients of the targets, for all `t` (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

/-- `∑ n^j c(n) e^{-(n-1)t} / 6 = 1 + O(e^{-2t})`. -/
noncomputable def rj (j : ℕ) (t : ℝ) : ℝ := th j 1 t - 1

lemma th_zero_eq (j : ℕ) (t : ℝ) : th j 0 t = Real.exp (-t) * th j 1 t := by
  unfold th
  rw [← tsum_mul_left]
  refine tsum_congr fun mn => ?_
  unfold thF
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

lemma thF_one (j : ℕ) (t : ℝ) : thF j 1 t 1 = 1 := by simp [thF]

/-- The sum without the first shell. -/
lemma rj_eq {j : ℕ} (hj : j ≤ 2) {t : ℝ} (ht : 18 / 5 ≤ t) :
    Summable (fun mn : {mn : ℕ × ℕ // mn ∉ ({(0, 0)} : Finset (ℕ × ℕ))} => thF j 1 t (q6 mn)) ∧
    rj j t = ∑' mn : {mn : ℕ × ℕ // mn ∉ ({(0, 0)} : Finset (ℕ × ℕ))}, thF j 1 t (q6 mn) := by
  have hs := th_summable hj le_rfl ht
  refine ⟨hs.subtype _, ?_⟩
  have h := hs.sum_add_tsum_subtype_compl {(0, 0)}
  rw [Finset.sum_singleton] at h
  have e : thF j 1 t (q6 (0, 0)) = 1 := thF_one j t
  rw [e] at h
  unfold rj th
  linarith

lemma q6_ge_three {mn : ℕ × ℕ} (h : mn ∉ ({(0, 0)} : Finset (ℕ × ℕ))) : 3 ≤ q6 mn := by
  obtain ⟨m, n⟩ := mn
  have h0 : ¬ (m = 0 ∧ n = 0) := fun h1 => h (by rw [h1.1, h1.2]; simp)
  unfold q6
  dsimp only
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : 1 ≤ n := by omega
    nlinarith
  · nlinarith [Nat.zero_le (m * n), Nat.zero_le (n ^ 2)]

lemma rj_nonneg {j : ℕ} (hj : j ≤ 2) {t : ℝ} (ht : 18 / 5 ≤ t) : 0 ≤ rj j t := by
  rw [(rj_eq hj ht).2]; exact tsum_nonneg fun _ => thF_nonneg _ _ _ _

lemma rj_decay {j : ℕ} (hj : j ≤ 2) {t0 t : ℝ} (ht0 : 18 / 5 ≤ t0) (ht : t0 ≤ t) :
    rj j t ≤ Real.exp (-2 * (t - t0)) * rj j t0 := by
  obtain ⟨s0, e0⟩ := rj_eq hj ht0
  obtain ⟨s1, e1⟩ := rj_eq hj (ht0.trans ht)
  rw [e0, e1, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun mn => ?_) s1 (s0.mul_left _)
  have h3 : (3 : ℝ) ≤ q6 mn := by exact_mod_cast q6_ge_three mn.2
  unfold thF
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith

lemma rj_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2) {t : ℝ} (ht : 18 / 5 ≤ t) : rj i t ≤ rj j t := by
  obtain ⟨s0, e0⟩ := rj_eq (hij.trans hj) ht
  obtain ⟨s1, e1⟩ := rj_eq hj ht
  rw [e0, e1]
  refine Summable.tsum_le_tsum (fun mn => ?_) s0 s1
  have h3 : (1 : ℝ) ≤ q6 mn := by exact_mod_cast le_trans (by norm_num) (q6_ge_three mn.2)
  unfold thF
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h3 hij) (Real.exp_pos _).le

/-- Numerical bound at a base point: `E ≥ e^{-t₀}`. -/
lemma rj_base {j : ℕ} (hj : j ≤ 2) {t0 E : ℝ} (ht0 : 18 / 5 ≤ t0) (hE : Real.exp (-t0) ≤ E) :
    rj j t0 ≤ 3 ^ j * E ^ 2 + 4 ^ j * E ^ 3 + 2 * 7 ^ j * E ^ 6 + 9 ^ j * E ^ 8 + 12 ^ j * E ^ 11 +
      9 / 10 ^ 13 := by
  have h := (abs_le.mp (th_near hj (σ := 1) le_rfl ht0)).2
  have hE0 : 0 < E := (Real.exp_pos _).trans_le hE
  have e : ∀ n k : ℕ, n = k + 1 → thF j 1 t0 n ≤ (n : ℝ) ^ j * E ^ k := fun n k hnk => by
    unfold thF
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : Real.exp (-((n : ℝ) - 1) * t0) = Real.exp (-t0) ^ k := by
      rw [← Real.exp_nat_mul, hnk]; congr 1; push_cast; ring
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hE k
  have a1 := thF_one j t0
  have a3 := e 3 2 rfl
  have a4 := e 4 3 rfl
  have a7 := e 7 6 rfl
  have a9 := e 9 8 rfl
  have a12 := e 12 11 rfl
  unfold rj
  push_cast at a3 a4 a7 a9 a12
  linarith

lemma exp_neg_le_inv {t b c : ℝ} (hc : 0 < c) (hb : b ≤ t) (h : c⁻¹ ≤ Real.exp b) :
    Real.exp (-t) ≤ c := by
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ hc (h.trans (Real.exp_le_exp.mpr hb))

lemma exp_neg_36269 : Real.exp (-(36269 / 10000)) ≤ 267 / 10000 := by
  refine exp_neg_le_inv (by norm_num) le_rfl ?_
  have e : Real.exp (36269 / 10000) = Real.exp 1 ^ 3 * Real.exp (6269 / 10000) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h1 : (27182 / 10000 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 3
  have h2 : (187 / 100 : ℝ) ≤ Real.exp (6269 / 10000) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [e]
  exact le_trans (by norm_num) (mul_le_mul h1 h2 (by norm_num) (by positivity))

lemma exp_neg_nat (k : ℕ) : Real.exp (-(k : ℝ)) ≤ ((271828 / 100000 : ℝ) ^ k)⁻¹ := by
  have e : Real.exp (-(k : ℝ)) = (Real.exp 1 ^ k)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, mul_one]
  rw [e]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) k)

/-- `(t - b) e^{-t}` decreases. -/
lemma lin_exp_le {t0 t b : ℝ} (ht : t0 ≤ t) (hb : 1 ≤ t0 - b) :
    (t - b) * Real.exp (-t) ≤ (t0 - b) * Real.exp (-t0) := by
  have h1 : t - b ≤ (t0 - b) * Real.exp (t - t0) := by
    have := Real.add_one_le_exp (t - t0)
    nlinarith
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

section bounds

variable {t : ℝ} (ht : 36269 / 10000 ≤ t)

include ht

lemma rj_small {j : ℕ} (hj : j ≤ 2) : 0 ≤ rj j t ∧ t * rj j t ≤ 25 / 1000 ∧ rj j t ≤ 7 / 1000 := by
  have h0 := rj_nonneg hj (by linarith : 18 / 5 ≤ t)
  have h1 := rj_decay hj (t0 := 36269 / 10000) (by norm_num) ht
  have h2 := rj_base (j := 2) le_rfl (t0 := 36269 / 10000) (by norm_num) exp_neg_36269
  have h3 := rj_mono hj le_rfl (t := 36269 / 10000) (by norm_num)
  have h4 : rj j (36269 / 10000) ≤ 68 / 10000 := by
    refine h3.trans (h2.trans ?_); norm_num
  have h5 : Real.exp (-2 * (t - 36269 / 10000)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have h6 : t * Real.exp (-2 * (t - 36269 / 10000)) ≤ 36269 / 10000 := by
    have h7 := Real.add_one_le_exp (2 * (t - 36269 / 10000))
    have h8 : Real.exp (-2 * (t - 36269 / 10000)) * Real.exp (2 * (t - 36269 / 10000)) = 1 := by
      rw [← Real.exp_add]; simp
    have h9 := Real.exp_pos (-2 * (t - 36269 / 10000))
    nlinarith
  have h9 := (Real.exp_pos (-2 * (t - 36269 / 10000))).le
  have h10 : 0 ≤ rj j (36269 / 10000) := rj_nonneg hj (by norm_num)
  refine ⟨h0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t)
    nlinarith
  · nlinarith

lemma rj_one_small : rj 1 t ≤ 3 / 1000 := by
  have h1 := rj_decay (j := 1) (by norm_num) (t0 := 36269 / 10000) (by norm_num) ht
  have h2 := rj_base (j := 1) (by norm_num) (t0 := 36269 / 10000) (by norm_num) exp_neg_36269
  have h4 : rj 1 (36269 / 10000) ≤ 3 / 1000 := by refine h2.trans ?_; norm_num
  have h5 : Real.exp (-2 * (t - 36269 / 10000)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have h10 : 0 ≤ rj 1 (36269 / 10000) := rj_nonneg (by norm_num) (by norm_num)
  nlinarith

/-- The coefficients of the direct targets. -/
lemma dir_bounds : |dirA t| ≤ 11 / 10 ∧ |dirB t| ≤ 1003 / 1000 * t := by
  obtain ⟨a0, a1, a2⟩ := rj_small ht (j := 1) (by norm_num)
  obtain ⟨b0, b1, b2⟩ := rj_small ht (j := 2) le_rfl
  have c := rj_one_small ht
  have m := mul_nonneg (by linarith : 0 ≤ t)
    (sub_nonneg.mpr (rj_mono (i := 1) (j := 2) (by norm_num) le_rfl (by linarith : 18 / 5 ≤ t)))
  have e1 : dirA t = -1 - rj 1 t + t * (rj 2 t - rj 1 t) := by unfold dirA dirB rj; ring
  have e2 : dirB t = -(t * (1 + rj 1 t)) := by unfold dirB rj; ring
  have d := mul_nonneg (by linarith : 0 ≤ t) a0
  constructor
  · rw [e1, abs_le]; constructor <;> nlinarith
  · rw [e2, abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith

/-- The coefficients of the dual targets. -/
lemma dual_bounds : 0 < dualN t ∧ dualN t ≤ 1 ∧ 0 ≤ dualN' t ∧ dualN' t ≤ 3 / 10 := by
  obtain ⟨z0, z1, z2⟩ := rj_small ht (j := 0) (by norm_num)
  obtain ⟨a0, a1, a2⟩ := rj_small ht (j := 1) (by norm_num)
  obtain ⟨b0, b1, b2⟩ := rj_small ht (j := 2) le_rfl
  have m12 := rj_mono (i := 1) (j := 2) (by norm_num) le_rfl (by linarith : 18 / 5 ≤ t)
  have d1 := mul_nonneg (by linarith : 0 ≤ t) a0
  have d2 := mul_nonneg (by linarith : 0 ≤ t) b0
  have ep := Real.exp_pos (-t)
  have e1 := lin_exp_le (b := 0) ht (by norm_num)
  have e2 := lin_exp_le (b := 2) ht (by norm_num)
  have e3 := exp_neg_36269
  have e4 : Real.exp (-t) ≤ 267 / 10000 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) e3
  have eN : dualN t = 1 - 6 * Real.exp (-t) * (t - 1 + t * rj 1 t - rj 0 t) := by
    unfold dualN; rw [th_zero_eq, th_zero_eq]; unfold rj; ring
  have eN' : dualN' t = 6 * Real.exp (-t) * (t - 2 + t * rj 2 t - 2 * rj 1 t) := by
    unfold dualN'; rw [th_zero_eq, th_zero_eq]; unfold rj; ring
  rw [eN, eN']
  refine ⟨?_, ?_, by apply mul_nonneg (by positivity); nlinarith, ?_⟩
  · nlinarith [mul_nonneg ep.le (sub_nonneg.mpr a1), mul_nonneg ep.le z0]
  · have : 0 ≤ t - 1 + t * rj 1 t - rj 0 t := by linarith
    nlinarith [mul_nonneg ep.le this]
  · nlinarith [mul_nonneg ep.le (sub_nonneg.mpr b1), mul_nonneg ep.le a0]

end bounds

/-! ### The difference `∑ (n² - n) c(n) e^{-(n-1)t} / 6` for `t ≥ 8` -/

lemma rd_decay {t0 t : ℝ} (ht0 : 18 / 5 ≤ t0) (ht : t0 ≤ t) :
    rj 2 t - rj 1 t ≤ Real.exp (-2 * (t - t0)) * (rj 2 t0 - rj 1 t0) := by
  obtain ⟨s0, e0⟩ := rj_eq (j := 2) le_rfl ht0
  obtain ⟨s1, e1⟩ := rj_eq (j := 2) le_rfl (ht0.trans ht)
  obtain ⟨s0', e0'⟩ := rj_eq (j := 1) (by norm_num) ht0
  obtain ⟨s1', e1'⟩ := rj_eq (j := 1) (by norm_num) (ht0.trans ht)
  rw [e0, e1, e0', e1', ← s1.tsum_sub s1', ← s0.tsum_sub s0', ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun mn => ?_) (s1.sub s1') ((s0.sub s0').mul_left _)
  have h3 : (3 : ℝ) ≤ q6 mn := by exact_mod_cast q6_ge_three mn.2
  have e : ∀ u : ℝ, thF 2 1 u (q6 mn) - thF 1 1 u (q6 mn) =
      ((q6 mn : ℝ) ^ 2 - q6 mn) * Real.exp (-((q6 mn : ℝ) - 1) * u) := fun u => by
    unfold thF; ring
  rw [e, e, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by nlinarith)
  nlinarith

lemma rd_base {t0 E : ℝ} (ht0 : 18 / 5 ≤ t0) (hE : Real.exp (-t0) ≤ E) :
    rj 2 t0 - rj 1 t0 ≤ 6 * E ^ 2 + 12 * E ^ 3 + 84 * E ^ 6 + 72 * E ^ 8 + 132 * E ^ 11 +
      18 / 10 ^ 13 := by
  have h := (abs_le.mp (th_near (j := 2) le_rfl (σ := 1) le_rfl ht0)).2
  have h' := (abs_le.mp (th_near (j := 1) (by norm_num) (σ := 1) le_rfl ht0)).1
  have hE0 : 0 < E := (Real.exp_pos _).trans_le hE
  have e : ∀ n k : ℕ, n = k + 1 →
      thF 2 1 t0 n - thF 1 1 t0 n ≤ ((n : ℝ) ^ 2 - n) * E ^ k := fun n k hnk => by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have e1 : thF 2 1 t0 n - thF 1 1 t0 n = ((n : ℝ) ^ 2 - n) * Real.exp (-t0) ^ k := by
      have : Real.exp (-((n : ℝ) - 1) * t0) = Real.exp (-t0) ^ k := by
        rw [← Real.exp_nat_mul, hnk]; congr 1; push_cast; ring
      unfold thF; rw [this]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hE k) (by nlinarith)
  have a1 := thF_one 2 t0
  have a1' := thF_one 1 t0
  have a3 := e 3 2 rfl
  have a4 := e 4 3 rfl
  have a7 := e 7 6 rfl
  have a9 := e 9 8 rfl
  have a12 := e 12 11 rfl
  unfold rj
  push_cast at a3 a4 a7 a9 a12
  linarith

/-- For `t ≥ 8` the quantity `ε = t (m₁ - m₀) / m₀` is tiny. -/
lemma eps_bounds {t : ℝ} (ht : 8 ≤ t) :
    0 ≤ t * (rj 2 t - rj 1 t) ∧ t * (rj 2 t - rj 1 t) ≤ 55 / 10 ^ 7 ∧
      t * (t * (rj 2 t - rj 1 t)) ≤ 44 / 10 ^ 6 := by
  have h0 := rj_mono (i := 1) (j := 2) (by norm_num) le_rfl (by linarith : 18 / 5 ≤ t)
  have h1 := rd_decay (t0 := 8) (by norm_num) ht
  have h8 := exp_neg_nat 8
  have h2 := rd_base (t0 := 8) (by norm_num) (by exact_mod_cast h8)
  have h4 : rj 2 8 - rj 1 8 ≤ 682 / 10 ^ 9 := by refine h2.trans ?_; norm_num
  have h10 := rj_mono (i := 1) (j := 2) (by norm_num) le_rfl (t := 8) (by norm_num)
  have h6 : t * Real.exp (-(t - 8)) ≤ 8 := by
    have h7 := Real.add_one_le_exp (t - 8)
    have h8 : Real.exp (-(t - 8)) * Real.exp (t - 8) = 1 := by rw [← Real.exp_add]; simp
    have h9 := Real.exp_pos (-(t - 8))
    nlinarith
  have h9 := (Real.exp_pos (-(t - 8))).le
  have h5 : Real.exp (-(t - 8)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have e : Real.exp (-2 * (t - 8)) = Real.exp (-(t - 8)) * Real.exp (-(t - 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e] at h1
  set u := Real.exp (-(t - 8))
  have hd : rj 2 t - rj 1 t ≤ u * u * (682 / 10 ^ 9) :=
    h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have ht0 : 0 ≤ t := by linarith
  have hs : t * (rj 2 t - rj 1 t) ≤ t * u * u * (682 / 10 ^ 9) :=
    (mul_le_mul_of_nonneg_left hd ht0).trans (le_of_eq (by ring))
  have hs2 : t * (t * (rj 2 t - rj 1 t)) ≤ (t * u) * (t * u) * (682 / 10 ^ 9) :=
    (mul_le_mul_of_nonneg_left hs ht0).trans (le_of_eq (by ring))
  refine ⟨mul_nonneg ht0 (by linarith), hs.trans ?_, hs2.trans ?_⟩
  · have : t * u * u ≤ 8 * 1 := mul_le_mul h6 h5 h9 (by norm_num)
    linarith
  · have : (t * u) * (t * u) ≤ 8 * 8 := mul_le_mul h6 h6 (by positivity) (by norm_num)
    linarith

/-- For `t ≥ 10` the quotient `N' / N` is small. -/
lemma dual_ratio {t : ℝ} (ht : 10 ≤ t) :
    dualN' t ≤ 22 / 10000 * dualN t ∧ Real.exp t * dualN' t ≤ 61 / 10 * t * dualN t := by
  have ht' : 36269 / 10000 ≤ t := by linarith
  have key : ∀ j ≤ 2, 0 ≤ rj j t ∧ t * rj j t ≤ 1 / 10 ^ 5 := by
    intro j hj
    have h1 := rj_decay hj (t0 := 10) (by norm_num) ht
    have h3 := rj_mono hj le_rfl (t := 10) (by norm_num)
    have h2 := rj_base (j := 2) le_rfl (t0 := 10) (by norm_num) (by exact_mod_cast exp_neg_nat 10)
    have h4 : rj j 10 ≤ 1 / 10 ^ 6 := by refine h3.trans (h2.trans ?_); norm_num
    have h6 : t * Real.exp (-2 * (t - 10)) ≤ 10 := by
      have h7 := Real.add_one_le_exp (2 * (t - 10))
      have h8 : Real.exp (-2 * (t - 10)) * Real.exp (2 * (t - 10)) = 1 := by
        rw [← Real.exp_add]; simp
      have h9 := Real.exp_pos (-2 * (t - 10))
      nlinarith
    have h10 : 0 ≤ rj j 10 := rj_nonneg hj (by norm_num)
    refine ⟨rj_nonneg hj (by linarith), ?_⟩
    have h11 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t)
    have h12 : t * (Real.exp (-2 * (t - 10)) * rj j 10) ≤ 10 * rj j 10 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h6 h10
    linarith
  obtain ⟨z0, z1⟩ := key 0 (by norm_num)
  obtain ⟨a0, a1⟩ := key 1 (by norm_num)
  obtain ⟨b0, b1⟩ := key 2 le_rfl
  have ep := Real.exp_pos (-t)
  have e0 := exp_neg_nat 10
  have e0' : Real.exp (-10) ≤ 4541 / 10 ^ 8 := by
    refine le_trans (by exact_mod_cast e0) ?_
    norm_num
  have e1 := lin_exp_le (b := 1) ht (by norm_num)
  have e2 := lin_exp_le (b := 2) ht (by norm_num)
  have e4 : Real.exp (-t) ≤ 4541 / 10 ^ 8 := le_trans (Real.exp_le_exp.mpr (by linarith)) e0'
  have eN : dualN t = 1 - 6 * Real.exp (-t) * (t - 1 + t * rj 1 t - rj 0 t) := by
    unfold dualN; rw [th_zero_eq, th_zero_eq]; unfold rj; ring
  have eN' : dualN' t = 6 * Real.exp (-t) * (t - 2 + t * rj 2 t - 2 * rj 1 t) := by
    unfold dualN'; rw [th_zero_eq, th_zero_eq]; unfold rj; ring
  have hN : 9975 / 10000 ≤ dualN t := by
    rw [eN]
    nlinarith [mul_nonneg ep.le (sub_nonneg.mpr a1), mul_nonneg ep.le z0]
  have hN' : dualN' t ≤ 219 / 100000 := by
    rw [eN']
    nlinarith [mul_nonneg ep.le (sub_nonneg.mpr b1), mul_nonneg ep.le a0]
  refine ⟨by linarith, ?_⟩
  have e5 : Real.exp t * dualN' t = 6 * (t - 2 + t * rj 2 t - 2 * rj 1 t) := by
    have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [eN']; linear_combination 6 * (t - 2 + t * rj 2 t - 2 * rj 1 t) * this
  rw [e5]
  nlinarith

end LJCheck
