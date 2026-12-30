import LJLow.VarB

/-!
# A lower bound for the variance of the energy: conclusion

We sum the inequality for given labels over the labels, and let the dilation tend to one.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LowStatement

/-- The variance of the energy. -/
noncomputable def evar (β : ℝ) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) : ℝ :=
  mean β Λ U fun x => (U x - mean β Λ U U) ^ 2

lemma exp_le_four (y : ℝ) : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * Real.exp |y| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 4
  have e : Complex.exp (y : ℂ) - ∑ m ∈ Finset.range 4, (y : ℂ) ^ m / m.factorial =
      ((Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6) : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    show |y| ^ 4 = y ^ 4 by rw [← abs_pow]; exact abs_of_nonneg (by positivity)] at h
  linarith [le_abs_self (Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6))]

lemma cosh_le_four (y : ℝ) : (Real.exp y + Real.exp (-y)) / 2 ≤ 1 + y ^ 2 / 2 + y ^ 4 * Real.exp |y| := by
  have h1 := exp_le_four y
  have h2 := exp_le_four (-y)
  rw [abs_neg] at h2
  have e2 : (-y) ^ 2 = y ^ 2 := by ring
  have e3 : (-y) ^ 3 = -y ^ 3 := by ring
  have e4 : (-y) ^ 4 = y ^ 4 := by ring
  rw [e2, e3, e4] at h2
  linarith

section
variable {N : ℕ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ} {c ρ K₃ CS G : ℝ} {F : Finset ℤ}
  {R : (Fin N × Fin 2 → ℤ) → Finset (Fin N)}

lemma Ens.shift (E : Ens Λ U c) (c' : ℝ) : Ens Λ U c' := by
  obtain ⟨K, hK⟩ := E.lb
  exact ⟨E.meas, E.fin, E.pos, E.mU, K + c' - c, by filter_upwards [hK] with x hx; linarith⟩

/-- The mean number of released particles. -/
noncomputable def rel (ρ : ℝ) (F : Finset ℤ) (R : (Fin N × Fin 2 → ℤ) → Finset (Fin N)) (x : Fin N → Plane) : ℝ :=
  ∑ Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F, bump ρ (unc Q) x * (R Q).card

lemma measurable_rel : Measurable (rel ρ F R) :=
  Finset.measurable_fun_sum _ fun _ _ => (continuous_bump.measurable).mul_const _

lemma rel_nonneg (x : Fin N → Plane) : 0 ≤ rel ρ F R x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (bump_nonneg x) (Nat.cast_nonneg _)

lemma VarHyp.labF (H : VarHyp Λ U c ρ K₃ CS G F R) {x : Fin N → Plane} (hx : x ∈ confs Λ N) (k : Fin N × Fin 2) (z : ℤ)
    (h : |x k.1 k.2 / ρ - z| < 1) : z ∈ F := H.lab _ (hx k.1) k.2 z h

lemma rel_le (H : VarHyp Λ U c ρ K₃ CS G F R) {x : Fin N → Plane} (hx : x ∈ confs Λ N) : rel ρ F R x ≤ N := by
  calc rel ρ F R x ≤ ∑ Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F, bump ρ (unc Q) x * N :=
        Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_le_univ (R Q)).trans (le_of_eq (Fintype.card_fin N))) (bump_nonneg x)
    _ = N := by rw [← Finset.sum_mul, sum_bump F (H.labF hx), one_mul]

/-- A lower bound for the number of released particles for all possible labels. -/
lemma le_rel (H : VarHyp Λ U c ρ K₃ CS G F R) {x : Fin N → Plane} (hx : x ∈ confs Λ N) {m : ℝ}
    (hm : ∀ Q, KU ρ (unc Q) x → m ≤ (R Q).card) : m ≤ rel ρ F R x := by
  calc m = ∑ Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F, bump ρ (unc Q) x * m := by
        rw [← Finset.sum_mul, sum_bump F (H.labF hx), one_mul]
    _ ≤ _ := Finset.sum_le_sum fun Q _ => by
        by_cases hQ : KU ρ (unc Q) x
        · exact mul_le_mul_of_nonneg_left (hm Q hQ) (bump_nonneg x)
        · rw [bump_zero hQ]; simp

lemma sum_int_bump (E : Ens Λ U c) (H : VarHyp Λ U c ρ K₃ CS G F R) {g : (Fin N → Plane) → ℝ}
    (hg : IntegrableOn g (confs Λ N)) :
    ∑ Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F, (∫ x in confs Λ N, bump ρ (unc Q) x * g x) = ∫ x in confs Λ N, g x := by
  rw [← integral_finsetSum _ fun Q _ => int_mul E (continuous_bump (ρ := ρ) (P := unc Q)).measurable (M := 1)
    (fun x => by rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one x) hg]
  refine setIntegral_congr_fun E.measBox fun x hx => ?_
  simp only [← Finset.sum_mul, sum_bump F (H.labF hx), one_mul]

/-- The sum over the labels. -/
lemma sum_ineq (E : Ens Λ U c) (H : VarHyp Λ U c ρ K₃ CS G F R) {t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hG : 0 ≤ G) (hK : 0 ≤ K₃)
    (hCS : 0 ≤ CS) {ε p q : ℝ} (h : PQ ε p q) (h4 : ε ≤ 1 / 4) (hεG : t * ε ^ 2 * G ≤ 1) (hcard : ε ^ 2 * N / 2 ≤ 1)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    (∫ x in confs Λ N, Real.exp (-t * U x)) + ε ^ 2 / 2 * (∫ x in confs Λ N, rel ρ F R x * Real.exp (-t * U x)) ≤
      α / 2 * (∫ x in confs Λ N, Real.exp (-(t * p ^ 2) * U x)) + α⁻¹ / 2 * (∫ x in confs Λ N, Real.exp (-(t * q ^ 2) * U x)) +
        ε ^ 2 * ((4 * t * K₃ + 2400 / (κ * ρ ^ 2)) * CS) * (∫ x in confs Λ N, (U x - c) * Real.exp (-t * U x)) +
        (1200 * ε ^ 2 * κ + 96000 * ε ^ 4) * (6 * N * ∫ x in confs Λ N, Real.exp (-t * U x)) := by
  have hε := h.e0
  have j1 := E.integrable_exp ht.le
  have key := Finset.sum_le_sum fun Q (_ : Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F) =>
    label_ineq E H hρ ht hG hK hCS h h4 hεG hcard hα hκ Q
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, one_mul] at key
  rw [sum_int_bump E H j1, sum_int_bump E H (E.integrable_exp (by positivity)), sum_int_bump E H (E.integrable_exp (by positivity)),
    sum_int_bump E H (by simpa only [pow_one] using E.integrable_pow ht 1)] at key
  have e1 : ∑ Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F, ε ^ 2 * (R Q).card / 2 *
      (∫ x in confs Λ N, bump ρ (unc Q) x * Real.exp (-t * U x)) = ε ^ 2 / 2 * ∫ x in confs Λ N, rel ρ F R x * Real.exp (-t * U x) := by
    have e2 : ∀ x : Fin N → Plane, rel ρ F R x * Real.exp (-t * U x) = ∑ Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F,
        (R Q).card * (bump ρ (unc Q) x * Real.exp (-t * U x)) := fun x => by
      unfold rel; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun Q _ => by ring
    simp_rw [e2]
    rw [integral_finsetSum _ fun Q _ => (int_mul E (continuous_bump (ρ := ρ) (P := unc Q)).measurable (M := 1)
      (fun x => by rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one x) j1).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [integral_const_mul]; ring
  rw [e1] at key
  have e3 : ∑ Q ∈ Fintype.piFinset fun _ : Fin N × Fin 2 => F, (∫ x in confs Λ N, bad ρ (unc Q) x * Real.exp (-t * U x)) ≤
      6 * N * ∫ x in confs Λ N, Real.exp (-t * U x) := by
    have ib : ∀ Q : Fin N × Fin 2 → ℤ, IntegrableOn (fun x => bad ρ (unc Q) x * Real.exp (-t * U x)) (confs Λ N) := fun Q =>
      int_mul E (measurable_bad (ρ := ρ) (P := unc Q)) (M := 2 * N) (fun x => by
        rw [abs_of_nonneg (bad_nonneg x)]; have := bad_le (ρ := ρ) (P := unc Q) x; rwa [Fintype.card_fin] at this) j1
    rw [← integral_finsetSum _ fun Q _ => ib Q, ← integral_const_mul]
    refine setIntegral_mono_on (integrable_finsetSum _ fun Q _ => ib Q) (j1.const_mul _) E.measBox fun x hx => ?_
    simp only [← Finset.sum_mul]
    have := sum_bad F (H.labF hx)
    rw [Fintype.card_fin] at this
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 1200 * ε ^ 2 * κ + 96000 * ε ^ 4 by positivity)
  linarith

/-- The two dilated partition functions in terms of the variance. -/
lemma cosh_mean (E : Ens Λ U c) {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, ∀ ε p q : ℝ, PQ ε p q → ε ≤ 1 / 4 →
    Real.exp (t * ε * mean t Λ U U) / 2 * (∫ x in confs Λ N, Real.exp (-(t * p ^ 2) * U x)) +
      (Real.exp (t * ε * mean t Λ U U))⁻¹ / 2 * (∫ x in confs Λ N, Real.exp (-(t * q ^ 2) * U x)) ≤
      (1 + (t * ε) ^ 2 / 2 * evar t Λ U) * (∫ x in confs Λ N, Real.exp (-t * U x)) + C * ε ^ 4 := by
  obtain ⟨m, hm⟩ : ∃ m, m = mean t Λ U U := ⟨_, rfl⟩
  have E' := E.shift m
  obtain ⟨K, hK⟩ := E'.lb
  have Z0 := E.integral_pos ht.le
  have j1 := E.integrable_exp ht.le
  have j2 := E'.integrable_pow ht 2
  have j3 := E'.integrable_pow (show 0 < 3 * t / 4 by positivity) 4
  refine ⟨t ^ 4 * Real.exp (t * |K| / 2) * Real.exp (-(t * m / 4)) *
    ∫ x in confs Λ N, (U x - m) ^ 4 * Real.exp (-(3 * t / 4) * U x), fun ε p q h h4 => ?_⟩
  have hε := h.e0
  have jp := E.integrable_exp (show 0 ≤ t * p ^ 2 by positivity)
  have jq := E.integrable_exp (show 0 ≤ t * q ^ 2 by positivity)
  have ev : evar t Λ U * (∫ x in confs Λ N, Real.exp (-t * U x)) = ∫ x in confs Λ N, (U x - m) ^ 2 * Real.exp (-t * U x) := by
    unfold evar; rw [← hm, mean, div_mul_cancel₀ _ Z0.ne']
  rw [← hm]
  have hp := h.hp
  have hq := h.hq
  have key : ∀ᵐ x ∂volume.restrict (confs Λ N), Real.exp (t * ε * m) / 2 * Real.exp (-(t * p ^ 2) * U x) +
      (Real.exp (t * ε * m))⁻¹ / 2 * Real.exp (-(t * q ^ 2) * U x) ≤ Real.exp (-t * U x) +
        (t * ε) ^ 2 / 2 * ((U x - m) ^ 2 * Real.exp (-t * U x)) +
        ε ^ 4 * (t ^ 4 * Real.exp (t * |K| / 2) * Real.exp (-(t * m / 4))) * ((U x - m) ^ 4 * Real.exp (-(3 * t / 4) * U x)) := by
    filter_upwards [hK] with x hx
    obtain ⟨y, hy⟩ : ∃ y, y = t * ε * (U x - m) := ⟨_, rfl⟩
    have e1 : Real.exp (t * ε * m) * Real.exp (-(t * p ^ 2) * U x) = Real.exp (-y) * Real.exp (-t * U x) := by
      rw [← Real.exp_add, ← Real.exp_add, hy, hp]; congr 1; ring
    have e2 : (Real.exp (t * ε * m))⁻¹ * Real.exp (-(t * q ^ 2) * U x) = Real.exp y * Real.exp (-t * U x) := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, hy, hq]; congr 1; ring
    have b1 := mul_le_mul_of_nonneg_right (cosh_le_four y) (Real.exp_pos (-t * U x)).le
    have b2 : Real.exp |y| * Real.exp (-t * U x) ≤ Real.exp (t * |K| / 2) * Real.exp (-(t * m / 4)) * Real.exp (-(3 * t / 4) * U x) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hV : -|K| ≤ U x - m := by linarith [le_abs_self K]
      have hV2 : |U x - m| ≤ U x - m + 2 * |K| := by
        rcases abs_cases (U x - m) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> linarith [abs_nonneg K]
      have hY : |y| ≤ t / 4 * (U x - m + 2 * |K|) := by
        rw [hy, abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul ?_ hV2 (abs_nonneg _) (by positivity)
        nlinarith
      nlinarith
    have b3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ y ^ 4 by positivity)
    have e3 : y ^ 4 = ε ^ 4 * t ^ 4 * (U x - m) ^ 4 := by rw [hy]; ring
    have e4 : y ^ 2 = (t * ε) ^ 2 * (U x - m) ^ 2 := by rw [hy]; ring
    calc _ = (Real.exp y + Real.exp (-y)) / 2 * Real.exp (-t * U x) := by linear_combination e1 / 2 + e2 / 2
      _ ≤ _ := b1
      _ = Real.exp (-t * U x) + y ^ 2 / 2 * Real.exp (-t * U x) + y ^ 4 * (Real.exp |y| * Real.exp (-t * U x)) := by ring
      _ ≤ Real.exp (-t * U x) + y ^ 2 / 2 * Real.exp (-t * U x) +
          y ^ 4 * (Real.exp (t * |K| / 2) * Real.exp (-(t * m / 4)) * Real.exp (-(3 * t / 4) * U x)) := by linarith
      _ = _ := by rw [e3, e4]; ring
  have k2 := integral_mono_ae ((jp.const_mul _).fun_add (jq.const_mul _)) ((j1.fun_add (j2.const_mul _)).fun_add (j3.const_mul _)) key
  rw [integral_add (jp.const_mul _) (jq.const_mul _), integral_add (j1.fun_add (j2.const_mul _)) (j3.const_mul _),
    integral_add j1 (j2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, ← ev] at k2
  linarith

/-- **The lower bound for the variance.** -/
theorem var_lower (E : Ens Λ U c) (H : VarHyp Λ U c ρ K₃ CS G F R) {t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hG : 0 ≤ G) (hK : 0 ≤ K₃)
    (hCS : 0 ≤ CS) {κ : ℝ} (hκ : 0 < κ) :
    mean t Λ U (rel ρ F R) - 2 * ((4 * t * K₃ + 2400 / (κ * ρ ^ 2)) * CS) * mean t Λ U (fun x => U x - c) - 14400 * κ * N ≤
      t ^ 2 * evar t Λ U := by
  obtain ⟨C, hC⟩ := cosh_mean E ht
  have Z0 := E.integral_pos ht.le
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ x in confs Λ N, Real.exp (-t * U x) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (4 * t * K₃ + 2400 / (κ * ρ ^ 2)) * CS := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = evar t Λ U := ⟨_, rfl⟩
  have m1 : ∫ x in confs Λ N, rel ρ F R x * Real.exp (-t * U x) = mean t Λ U (rel ρ F R) * Z := by
    rw [mean, hZ, div_mul_cancel₀ _ Z0.ne']
  have m2 : ∫ x in confs Λ N, (U x - c) * Real.exp (-t * U x) = mean t Λ U (fun x => U x - c) * Z := by
    rw [mean, hZ, div_mul_cancel₀ _ Z0.ne']
  rw [← hA, ← hV]
  obtain ⟨r, hr⟩ : ∃ r, r = mean t Λ U (rel ρ F R) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = mean t Λ U (fun x => U x - c) := ⟨_, rfl⟩
  rw [← hr] at m1 ⊢
  rw [← he] at m2 ⊢
  rw [← hZ] at Z0
  -- for small `ε`
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r - 2 * A * e - 14400 * κ * N ≤ t ^ 2 * V + (2 * C / Z + 1152000 * N) * ε ^ 2 := by
    have t1 : Tendsto (fun ε : ℝ => t * ε ^ 2 * G) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => t * ε ^ 2 * G) (𝓝 0) (𝓝 (t * 0 ^ 2 * G)) := Continuous.tendsto (by fun_prop) 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun ε : ℝ => ε ^ 2 * N / 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ε ^ 2 * N / 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 * N / 2)) := Continuous.tendsto (by fun_prop) 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t3 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    filter_upwards [t1.eventually (gt_mem_nhds zero_lt_one), t2.eventually (gt_mem_nhds zero_lt_one),
      t3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)), self_mem_nhdsWithin] with ε h1 h2 h3 h0
    have h0' : (0 : ℝ) < ε := h0
    obtain ⟨p, q, h⟩ : ∃ p q, PQ ε p q := ⟨_, _, exists_PQ h0' (h3.le.trans (by norm_num))⟩
    have s1 := sum_ineq E H hρ ht hG hK hCS h h3.le h1.le h2.le (Real.exp_pos (t * ε * mean t Λ U U)) hκ
    have s2 := hC ε p q h h3.le
    rw [m1, m2, ← hZ, ← hA] at s1
    rw [← hZ, ← hV] at s2
    have s3 : ε ^ 2 / 2 * (r * Z) ≤ (t * ε) ^ 2 / 2 * V * Z + C * ε ^ 4 + ε ^ 2 * A * (e * Z) +
      (1200 * ε ^ 2 * κ + 96000 * ε ^ 4) * (6 * N * Z) := by linarith
    have p1 : 0 < ε ^ 2 / 2 * Z := by positivity
    refine le_of_mul_le_mul_left ?_ p1
    have e5 : ε ^ 2 / 2 * Z * (t ^ 2 * V + (2 * C / Z + 1152000 * N) * ε ^ 2) =
        (t * ε) ^ 2 / 2 * V * Z + C * ε ^ 4 + 576000 * ε ^ 4 * N * Z := by field_simp; ring
    rw [e5]
    linarith
  have lim : Tendsto (fun ε : ℝ => t ^ 2 * V + (2 * C / Z + 1152000 * N) * ε ^ 2) (𝓝[>] 0) (𝓝 (t ^ 2 * V)) := by
    have : Tendsto (fun ε : ℝ => t ^ 2 * V + (2 * C / Z + 1152000 * N) * ε ^ 2) (𝓝 0)
        (𝓝 (t ^ 2 * V + (2 * C / Z + 1152000 * N) * 0 ^ 2)) := Continuous.tendsto (by fun_prop) 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim ev

end

end LJ.Low