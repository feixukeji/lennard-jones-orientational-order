import LJ.Num.HBounds
import LJ.Num.Jets

/-!
# Exponential integrals

`Ei p z = ∫₀¹ τ^{p-2} e^{-z/τ} dτ = E_p(z)` for every integer `p` and `z > 0`, and the march
computing `G₁(z) = e^z E₁(z)`.
-/

open MeasureTheory Set
open scoped Real Topology

namespace LJCheck

attribute [local irreducible] mkA6 kappaR zetaR

noncomputable def Ei (p : ℤ) (z : ℝ) : ℝ := ∫ τ in (0 : ℝ)..1, τ ^ (p - 2) * Real.exp (-z / τ)

noncomputable def Gs (p : ℤ) (z : ℝ) : ℝ := Real.exp z * Ei p z

lemma zpow_exp_le (n : ℤ) {z : ℝ} (hz : 0 < z) :
    ∃ C, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, τ ^ n * Real.exp (-z / τ) ≤ C := by
  set m := (-n).toNat with hm
  refine ⟨max 1 ((m.factorial : ℝ) / z ^ m), le_max_of_le_left zero_le_one, fun τ hτ => ?_⟩
  have hτ0 := hτ.1
  have he : Real.exp (-z / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg hz.le hτ0.le)
  rcases le_or_gt 0 n with hn | hn
  · have h1 : τ ^ n ≤ 1 := zpow_le_one₀ hτ0 hτ.2 hn
    exact le_max_of_le_left (mul_le_one₀ h1 (Real.exp_pos _).le he)
  · refine le_max_of_le_right ?_
    have e : n = -(m : ℤ) := by omega
    rw [e, zpow_neg, zpow_natCast]
    have h := Real.pow_div_factorial_le_exp (z / τ) (div_nonneg hz.le hτ0.le) m
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [div_le_iff₀ hfac, div_pow] at h
    rw [neg_div, Real.exp_neg, le_div_iff₀ (pow_pos hz m)]
    have h2 := mul_le_mul_of_nonneg_left h
      (show (0 : ℝ) ≤ (Real.exp (z / τ))⁻¹ by positivity)
    have h3 : (Real.exp (z / τ))⁻¹ * (z ^ m / τ ^ m) =
        (τ ^ m)⁻¹ * (Real.exp (z / τ))⁻¹ * z ^ m := by ring
    rw [h3, inv_mul_cancel_left₀ (Real.exp_pos _).ne'] at h2
    exact h2

lemma measurable_Ei_integrand (n : ℤ) (z : ℝ) :
    Measurable (fun τ : ℝ => τ ^ n * Real.exp (-z / τ)) := by fun_prop

lemma Ei_integrable (n : ℤ) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (fun τ : ℝ => τ ^ n * Real.exp (-z / τ)) volume 0 1 := by
  obtain ⟨C, hC0, hC⟩ := zpow_exp_le n hz
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
  refine IntegrableOn.of_bound (by simp) (measurable_Ei_integrand n z).aestronglyMeasurable C ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (zpow_nonneg hτ.1.le _) (Real.exp_pos _).le)]
  exact hC τ hτ

lemma hasDerivAt_Ei (p : ℤ) {z : ℝ} (hz : 0 < z) : HasDerivAt (Ei p) (-Ei (p - 1) z) z := by
  have hz2 : 0 < z / 2 := by positivity
  obtain ⟨C, hC0, hC⟩ := zpow_exp_le (p - 3) hz2
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun x τ => τ ^ (p - 2) * Real.exp (-x / τ))
    (F' := fun x τ => -(τ ^ (p - 3) * Real.exp (-x / τ))) (x₀ := z) (a := 0) (b := 1)
    (s := Ioi (z / 2)) (bound := fun _ => C)
    (Ioi_mem_nhds (by linarith))
    (Filter.Eventually.of_forall fun x => (measurable_Ei_integrand _ x).aestronglyMeasurable)
    (Ei_integrable _ hz)
    (measurable_Ei_integrand _ z).neg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ hτ x hx => by
      rw [uIoc_of_le zero_le_one] at hτ
      rw [norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (zpow_nonneg hτ.1.le _) (Real.exp_pos _).le)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hτ.1.le _)) (hC τ hτ)
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hτ.1.le)
      exact neg_le_neg (le_of_lt hx))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ hτ x _ => by
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ0 : τ ≠ 0 := hτ.1.ne'
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x / τ)) (Real.exp (-x / τ) * (-1 / τ)) x :=
        ((hasDerivAt_id x).neg.div_const τ).exp
      refine (h1.const_mul (τ ^ (p - 2))).congr_deriv ?_
      have e : τ ^ (p - 3) = τ ^ (p - 2) / τ := by
        rw [show p - 3 = p - 2 - 1 by ring, zpow_sub_one₀ hτ0, div_eq_mul_inv]
      rw [e]; ring)
  have h2 := h.2
  have e : (∫ τ in (0 : ℝ)..1, -(τ ^ (p - 3) * Real.exp (-z / τ))) = -Ei (p - 1) z := by
    rw [intervalIntegral.integral_neg]
    unfold Ei
    rw [show p - 1 - 2 = p - 3 by ring]
  rw [e] at h2
  exact h2

/-- `p E_{p+1}(z) + z E_p(z) = e^{-z}` for every integer `p`. -/
lemma Ei_rec (p : ℤ) {z : ℝ} (hz : 0 < z) :
    (p : ℝ) * Ei (p + 1) z + z * Ei p z = Real.exp (-z) := by
  set f : ℝ → ℝ := fun τ => if τ = 0 then 0 else τ ^ p * Real.exp (-z / τ) with hf
  obtain ⟨C, hC0, hC⟩ := zpow_exp_le (p - 1) hz
  have hfb : ∀ τ ∈ Ioc (0 : ℝ) 1, f τ = τ * (τ ^ (p - 1) * Real.exp (-z / τ)) := by
    intro τ hτ
    have h0 : τ ≠ 0 := hτ.1.ne'
    rw [hf]; dsimp only
    rw [if_neg h0, zpow_sub_one₀ h0]
    field_simp
  have hd : ∀ τ : ℝ, 0 < τ → HasDerivAt f
      ((p : ℝ) * (τ ^ (p - 1) * Real.exp (-z / τ)) + z * (τ ^ (p - 2) * Real.exp (-z / τ))) τ := by
    intro τ hτ
    have h0 : τ ≠ 0 := hτ.ne'
    have h1 := hasDerivAt_zpow p τ (Or.inl h0)
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-z / τ))
        (Real.exp (-z / τ) * (z / τ ^ 2)) τ := by
      have h3 := (hasDerivAt_const τ (-z)).div (hasDerivAt_id τ) h0
      exact (h3.congr_deriv (by simp)).exp
    refine ((h1.mul h2).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds h0] with x hx
      rw [hf]; simp [hx]
    · have e : τ ^ (p - 2) = τ ^ p / τ ^ 2 := by
        rw [zpow_sub₀ h0, zpow_two, sq]
      rw [e]; ring
  have hcont : ContinuousOn f (Icc 0 1) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with h | h
    · subst h
      have h0 : f 0 = 0 := by simp [hf]
      rw [ContinuousWithinAt, h0]
      refine squeeze_zero_norm' (a := fun x => C * x) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rcases eq_or_lt_of_le hx.1 with h | h
        · rw [← h, h0]; simp
        · have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨h, hx.2⟩
          rw [hfb x hx', Real.norm_eq_abs, abs_mul, abs_of_pos h,
            abs_of_nonneg (mul_nonneg (zpow_nonneg h.le _) (Real.exp_pos _).le), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC x hx') h.le
      · have : Filter.Tendsto (fun x : ℝ => C * x) (𝓝 0) (𝓝 (C * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    · exact (hd τ h).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun τ : ℝ => (p : ℝ) * (τ ^ (p - 1) * Real.exp (-z / τ)) +
      z * (τ ^ (p - 2) * Real.exp (-z / τ))) volume 0 1 :=
    ((Ei_integrable _ hz).const_mul _).add ((Ei_integrable _ hz).const_mul _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun τ hτ => hd τ hτ.1) hint
  rw [intervalIntegral.integral_add ((Ei_integrable _ hz).const_mul _)
    ((Ei_integrable _ hz).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have e1 : f 1 = Real.exp (-z) := by simp [hf]
  have e0 : f 0 = 0 := by simp [hf]
  rw [e1, e0, sub_zero] at h
  unfold Ei
  rw [show p + 1 - 2 = p - 1 by ring]
  exact h

lemma Ei_nonneg (p : ℤ) (z : ℝ) : 0 ≤ Ei p z := by
  refine intervalIntegral.integral_nonneg zero_le_one fun τ hτ => ?_
  exact mul_nonneg (zpow_nonneg hτ.1 _) (Real.exp_pos _).le

lemma Ei_antitone (p : ℤ) {z w : ℝ} (hz : 0 < z) (h : z ≤ w) : Ei p w ≤ Ei p z := by
  refine intervalIntegral.integral_mono_on zero_le_one (Ei_integrable _ (hz.trans_le h))
    (Ei_integrable _ hz) fun τ hτ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hτ.1 _)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hτ.1)

lemma Ei_antitone_index {p q : ℤ} (hpq : p ≤ q) {z : ℝ} (hz : 0 < z) : Ei q z ≤ Ei p z := by
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one (Ei_integrable _ hz)
    (Ei_integrable _ hz) ?_
  have h0 : ∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) 1)), τ ∈ Ioc (0 : ℝ) 1 := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [h0] with τ hτ
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact zpow_le_zpow_right_of_le_one₀ hτ.1 hτ.2 (by omega)

lemma Ei_le_inv (p : ℕ) (hp : 2 ≤ p) {z : ℝ} (hz : 0 < z) : Ei p z ≤ 1 / ((p : ℝ) - 1) := by
  have e : (∫ τ in (0 : ℝ)..1, τ ^ (p - 2)) = 1 / ((p : ℝ) - 1) := by
    rw [integral_pow]
    have h1 : p - 2 + 1 = p - 1 := by omega
    have h2 : ((p - 2 : ℕ) : ℝ) + 1 = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp]; push_cast; ring
    rw [h1, h2, one_pow, zero_pow (by omega : p - 1 ≠ 0), sub_zero]
  rw [← e]
  have e2 : ((p : ℤ) - 2) = ((p - 2 : ℕ) : ℤ) := by omega
  unfold Ei
  rw [e2]
  simp only [zpow_natCast]
  refine intervalIntegral.integral_mono_on zero_le_one ?_
    ((continuous_pow _).intervalIntegrable _ _) fun τ hτ => ?_
  · have := Ei_integrable ((p - 2 : ℕ) : ℤ) hz
    simpa only [zpow_natCast] using this
  · refine mul_le_of_le_one_right (pow_nonneg hτ.1 _) ?_
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg hz.le hτ.1)

lemma Ei_zero_eq {z : ℝ} (hz : 0 < z) : Ei 0 z = Real.exp (-z) / z := by
  have h := Ei_rec 0 hz
  rw [Int.cast_zero, zero_mul, zero_add] at h
  rw [eq_div_iff hz.ne', mul_comm]; exact h

lemma Ei_le_exp {p : ℤ} (hp : 0 ≤ p) {z : ℝ} (hz : 0 < z) : Ei p z ≤ Real.exp (-z) / z :=
  (Ei_antitone_index hp hz).trans_eq (Ei_zero_eq hz)

/-! ### The scaled integrals -/

lemma Gs_nonneg (p : ℤ) (z : ℝ) : 0 ≤ Gs p z := mul_nonneg (Real.exp_pos _).le (Ei_nonneg _ _)

lemma Gs_zero {z : ℝ} (hz : 0 < z) : Gs 0 z = 1 / z := by
  unfold Gs
  rw [Ei_zero_eq hz, Real.exp_neg]
  field_simp

lemma Gs_rec (p : ℤ) {z : ℝ} (hz : 0 < z) : (p : ℝ) * Gs (p + 1) z + z * Gs p z = 1 := by
  unfold Gs
  have h2 : Real.exp z * ((p : ℝ) * Ei (p + 1) z + z * Ei p z) =
      Real.exp z * Real.exp (-z) := by rw [Ei_rec p hz]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linear_combination h2

lemma Gs_one_le {z : ℝ} (hz : 0 < z) : Gs 1 z ≤ 1 / z := by
  rw [← Gs_zero hz]
  exact mul_le_mul_of_nonneg_left (Ei_antitone_index (by norm_num) hz) (Real.exp_pos _).le

lemma Ei_eq_Gs (p : ℤ) (z : ℝ) : Ei p z = Real.exp (-z) * Gs p z := by
  unfold Gs
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### The jet of `E_p` -/

noncomputable def EiJet (p : ℤ) (k : ℕ) (z : ℝ) : ℝ := (-1) ^ k / (k.factorial : ℝ) * Ei (p - k) z

lemma isJet_Ei (p : ℤ) : IsJet (EiJet p) := by
  intro k z hz
  have h := (hasDerivAt_Ei (p - k) hz).const_mul ((-1 : ℝ) ^ k / (k.factorial : ℝ))
  refine h.congr_deriv ?_
  unfold EiJet
  have e : p - (k : ℤ) - 1 = p - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, Nat.factorial_succ, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### The march for `G₁` -/

lemma terms_mem {g0 rho : RB} {h x : ℝ} {hb xb : RB} (hh : hb.Mem h) (hx : xb.Mem (h / x))
    (x0 : 0 < x) {g : ℝ} (hg : g0.Mem g) (hg1 : g = Gs 1 x ∨ g0 = RB.zero) (hr : rho = RB.ofInt 1)
    (k : ℕ) :
    let s := iterFn (g0, rho)
      (fun k p => ((xb * (p.2 + p.1.mulInt k)).divNat (k + 1), (p.2 * hb).divNat (k + 1))) k
    s.2.Mem (h ^ k / (k.factorial : ℝ)) ∧
      (1 ≤ k → s.1.Mem (h ^ k / (k.factorial : ℝ) * Gs (1 - k) x)) ∧
      (g = Gs 1 x → k = 0 → s.1.Mem (Gs 1 x)) := by
  induction k with
  | zero =>
    refine ⟨?_, fun hk => absurd hk (by omega), fun e _ => ?_⟩
    · simp only [iterFn, hr, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      simpa using RB.mem_ofInt 1
    · simp only [iterFn]; rw [← e]; exact hg
  | succ k ih =>
    intro s
    set s' := iterFn (g0, rho)
      (fun k p => ((xb * (p.2 + p.1.mulInt k)).divNat (k + 1), (p.2 * hb).divNat (k + 1))) k
      with hs'
    have hs : s = ((xb * (s'.2 + s'.1.mulInt k)).divNat (k + 1), (s'.2 * hb).divNat (k + 1)) := rfl
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine ⟨?_, fun _ => ?_, fun _ h => absurd h (by omega)⟩
    · rw [hs]
      have h3 := RB.mem_divNat (k := k + 1) (Nat.succ_pos k) (RB.mem_mul ih.1 hh)
      have e : h ^ (k + 1) / ((k + 1).factorial : ℝ) =
          h ^ k / (k.factorial : ℝ) * h / ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; field_simp
      rw [e]; exact h3
    · rw [hs]
      -- the term `k t_k`
      have hkt : (s'.1.mulInt k).Mem ((k : ℝ) * (h ^ k / (k.factorial : ℝ) * Gs (1 - k) x)) := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          simp only [Nat.cast_zero, zero_mul]
          unfold RB.Mem RB.mulInt
          simp
        · have := RB.mem_mulInt (k : ℤ) (ih.2.1 hk0)
          simpa using this
      have h3 := RB.mem_divNat (k := k + 1) (Nat.succ_pos k)
        (RB.mem_mul hx (RB.mem_add ih.1 hkt))
      have hrec := Gs_rec (-(k : ℤ)) x0
      have e1 : -(k : ℤ) + 1 = 1 - k := by ring
      rw [e1] at hrec
      have hG : Gs (-(k : ℤ)) x = (1 + (k : ℝ) * Gs (1 - k) x) / x := by
        rw [eq_div_iff x0.ne']
        push_cast at hrec
        linear_combination hrec
      have e2 : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
      have e : h ^ (k + 1) / ((k + 1).factorial : ℝ) * Gs (1 - ((k + 1 : ℕ) : ℤ)) x =
          h / x * (h ^ k / (k.factorial : ℝ) +
            (k : ℝ) * (h ^ k / (k.factorial : ℝ) * Gs (1 - k) x)) / ((k + 1 : ℕ) : ℝ) := by
        rw [e2, hG, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        push_cast
        field_simp
      rw [e]; exact h3

lemma mem_g1Step {z0 z1 g0 : RB} {x0 x1 : ℝ} (h0 : z0.Mem x0) (h1 : z1.Mem x1)
    (hg : g0.Mem (Gs 1 x0)) (p0 : z0.pos = true) (p1 : z1.pos = true) (hle : x1 ≤ x0) :
    (g1Step z0 z1 g0).Mem (Gs 1 x1) := by
  have hx0 := RB.pos_of_mem h0 p0
  have hx1 := RB.pos_of_mem h1 p1
  set h : ℝ := x0 - x1 with hhd
  have hh0 : 0 ≤ h := by linarith
  have hh : (z0 - z1).Mem h := RB.mem_sub h0 h1
  have hq0 : ((z0 - z1) * RB.inv z0).Mem (h / x0) := by
    rw [div_eq_mul_inv]; exact RB.mem_mul hh (RB.mem_inv h0 p0)
  have hq1 : ((z0 - z1) * RB.inv z1).Mem (h / x1) := by
    rw [div_eq_mul_inv]; exact RB.mem_mul hh (RB.mem_inv h1 p1)
  -- the two sequences
  have hA := fun k => terms_mem (g0 := g0) (rho := RB.ofInt 1) (h := h) (x := x0) (hb := z0 - z1)
    (xb := (z0 - z1) * RB.inv z0) hh hq0 hx0 hg (Or.inl rfl) rfl k
  have hB := terms_mem (g0 := RB.zero) (rho := RB.ofInt 1) (h := h) (x := x1) (hb := z0 - z1)
    (xb := (z0 - z1) * RB.inv z1) hh hq1 hx1 (g := 0) RB.mem_zero (Or.inr rfl) rfl 48
  have hR := hB.2.1 (by norm_num)
  -- Taylor expansion of `E₁`
  have hT : |Ei 1 x1 - ∑ k ∈ Finset.range 48, h ^ k / (k.factorial : ℝ) * Ei (1 - k) x0| ≤
      h ^ 48 / ((48 : ℕ).factorial : ℝ) * Ei (1 - 48) x1 := by
    rcases eq_or_lt_of_le hh0 with hz | hz
    · have e : x1 = x0 := by linarith
      rw [← hz, e, Finset.sum_range_succ']
      simp
    · have hfac : (0 : ℝ) < ((48 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 48
      have hB' : ∀ y ∈ Icc (x0 - h) (x0 + h),
          |EiJet 1 48 y| * h ^ 48 ≤ h ^ 48 / ((48 : ℕ).factorial : ℝ) * Ei (1 - 48) x1 := by
        intro y hy
        have hy1 : x1 ≤ y := le_trans (by linarith) hy.1
        have hsign : ((-1 : ℝ)) ^ 48 = 1 := by norm_num
        unfold EiJet
        rw [hsign, abs_mul, abs_of_pos (by positivity), abs_of_nonneg (Ei_nonneg _ _)]
        have h3 := Ei_antitone (1 - 48) hx1 hy1
        have e : ((48 : ℕ) : ℤ) = 48 := rfl
        rw [e]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
          (pow_nonneg hh0 _)).trans (le_of_eq (by ring))
      have h4 := taylor_bound (isJet_Ei 1) hz (by linarith : h < x0) 48 hB' (σ := -1) (by simp)
      have e1 : x0 + h * -1 = x1 := by rw [hhd]; ring
      rw [e1, abs_neg, abs_one, one_pow, mul_one] at h4
      have e2 : EiJet 1 0 x1 = Ei 1 x1 := by simp [EiJet]
      have e3 : ∑ k ∈ Finset.range 48, EiJet 1 k x0 * h ^ k * (-1) ^ k =
          ∑ k ∈ Finset.range 48, h ^ k / (k.factorial : ℝ) * Ei (1 - k) x0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold EiJet
        have : ((-1 : ℝ)) ^ k * (-1) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination (h ^ k / (k.factorial : ℝ) * Ei (1 - k) x0) * this
      rwa [e2, e3] at h4
  -- assemble
  unfold g1Step
  dsimp only
  set S := sumRB (fun k => ((iterArr (g0, RB.ofInt 1)
    (fun k p => (((z0 - z1) * RB.inv z0 * (p.2 + p.1.mulInt k)).divNat (k + 1),
      (p.2 * (z0 - z1)).divNat (k + 1))) 47).getD k (RB.zero, RB.zero)).1) 48 with hS
  have hSm : S.Mem (∑ k ∈ Finset.range 48, h ^ k / (k.factorial : ℝ) * Gs (1 - k) x0) := by
    refine mem_sumRB fun k hk => ?_
    rw [iterArr_getD _ _ _ _ _ (by omega : k ≤ 47)]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have := (hA 0).2.2 rfl rfl
      simpa using this
    · exact (hA k).2.1 hk0
  have hexp : (rbexp (-(z0 - z1))).Mem (Real.exp (-h)) := mem_rbexp (RB.mem_neg hh)
  have hmain := RB.mem_mul hexp hSm
  refine RB.mem_widen _ hmain ?_
  -- the remainder
  set R := (g1Terms (z0 - z1) ((z0 - z1) * RB.inv z1) RB.zero 48).1 with hRd
  have hRm : R.Mem (h ^ 48 / ((48 : ℕ).factorial : ℝ) * Gs (1 - 48) x1) := hR
  have hmainval : Gs 1 x1 - Real.exp (-h) *
      (∑ k ∈ Finset.range 48, h ^ k / (k.factorial : ℝ) * Gs (1 - k) x0) =
      Real.exp x1 * (Ei 1 x1 - ∑ k ∈ Finset.range 48, h ^ k / (k.factorial : ℝ) * Ei (1 - k) x0) := by
    unfold Gs
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : Real.exp (-h) * Real.exp x0 = Real.exp x1 := by
      rw [← Real.exp_add]; congr 1; rw [hhd]; ring
    rw [← e]; ring
  have hbound : |Gs 1 x1 - Real.exp (-h) *
      (∑ k ∈ Finset.range 48, h ^ k / (k.factorial : ℝ) * Gs (1 - k) x0)| ≤
      h ^ 48 / ((48 : ℕ).factorial : ℝ) * Gs (1 - 48) x1 := by
    rw [hmainval, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le).trans (le_of_eq ?_)
    unfold Gs; ring
  have hR2 := RB.abs_le_absHi hRm
  have hR0 : 0 ≤ h ^ 48 / ((48 : ℕ).factorial : ℝ) * Gs (1 - 48) x1 :=
    mul_nonneg (div_nonneg (pow_nonneg hh0 _) (Nat.cast_nonneg _)) (Gs_nonneg _ _)
  rw [abs_of_nonneg hR0] at hR2
  have hn : (0 : ℤ) ≤ R.absHi := by unfold RB.absHi; positivity
  have e : ((R.absHi.toNat : ℕ) : ℝ) = (R.absHi : ℝ) := by
    have : ((R.absHi.toNat : ℕ) : ℤ) = R.absHi := Int.toNat_of_nonneg hn
    exact_mod_cast this
  rw [e]
  exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans hR2

lemma mem_g1March {x : ℝ} {z : RB} (hz : z.Mem x) :
    ∀ (f : ℕ) (z0 g0 g : RB) (x0 : ℝ), z0.Mem x0 → g0.Mem (Gs 1 x0) →
      g1March f z0 g0 z = some g → g.Mem (Gs 1 x) := by
  intro f
  induction f with
  | zero => intro z0 g0 g x0 _ _ h; simp [g1March] at h
  | succ f ih =>
    intro z0 g0 g x0 h0 hg h
    rw [g1March] at h
    set z1 : RB := ⟨max (3 * z0.mid / 4) (z0.mid - 6 * unit), 0⟩ with hz1
    have h1 : z1.Mem ((z1.mid : ℝ) / 2 ^ 80) := by
      unfold RB.Mem
      rw [div_mul_cancel₀ _ (by positivity)]
      simp [hz1]
    split at h
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_iff] at hcond
        obtain ⟨⟨p0, p1⟩, hle⟩ := hcond
        have hle' : (z1.mid : ℝ) / 2 ^ 80 ≤ x0 := by
          have a1 := RB.lo_le h0
          have a2 : ((z1.hi : ℤ) : ℝ) ≤ (z0.lo : ℝ) := by exact_mod_cast hle
          have a3 : z1.hi = z1.mid := by simp [RB.hi, hz1]
          rw [a3] at a2
          rw [div_le_iff₀ (by positivity)]
          linarith
        exact ih z1 _ g _ h1 (mem_g1Step h0 h1 hg p0 p1 hle') h
      · exact absurd h (by simp)
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_iff] at hcond
        obtain ⟨⟨p0, p1⟩, hle⟩ := hcond
        have hle' : x ≤ x0 := by
          have a1 := RB.lo_le h0
          have a2 : ((z.hi : ℤ) : ℝ) ≤ (z0.lo : ℝ) := by exact_mod_cast hle
          have a3 := RB.le_hi hz
          have : x * 2 ^ 80 ≤ x0 * 2 ^ 80 := by linarith
          exact le_of_mul_le_mul_right this (by positivity)
        rw [Option.some.injEq] at h
        rw [← h]
        exact mem_g1Step h0 hz hg p0 p1 hle'
      · exact absurd h (by simp)

lemma mem_g1At {x : ℝ} {z g : RB} (hz : z.Mem x) (h : g1At z = some g) : g.Mem (Gs 1 x) := by
  unfold g1At at h
  dsimp only at h
  set Z := g1Start z with hZd
  have hZ : 81 ≤ Z := by rw [hZd]; unfold g1Start; omega
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
  have h0 : (RB.ofInt (Z : ℤ)).Mem (Z : ℝ) := by simpa using RB.mem_ofInt (Z : ℤ)
  refine mem_g1March hz _ _ _ _ _ h0 ?_ h
  set m : ℤ := unit / ((2 * Z : ℕ) : ℤ) with hm
  have hd := ediv_bounds unit ((2 * Z : ℕ) : ℤ) (by positivity)
  rw [← hm, unit_cast] at hd
  have hm0 : 0 ≤ m := Int.ediv_nonneg (by decide) (by positivity)
  have hG : Gs 1 (Z : ℝ) ≤ 1 / (Z : ℝ) := Gs_one_le hZ0
  have hG0 := Gs_nonneg 1 (Z : ℝ)
  have e2 : ((((2 * Z : ℕ) : ℤ)) : ℝ) = 2 * (Z : ℝ) := by push_cast; ring
  rw [e2] at hd
  unfold RB.Mem
  dsimp only
  have e : (((m.toNat + 2 : ℕ)) : ℝ) = (m : ℝ) + 2 := by
    have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
    have h' : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
    rw [Nat.cast_add, h', Nat.cast_ofNat]
  rw [e, abs_le]
  have hG' : Gs 1 (Z : ℝ) * 2 ^ 80 ≤ 2 * (2 ^ 80 / (2 * (Z : ℝ))) := by
    refine (mul_le_mul_of_nonneg_right hG (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hG0' := mul_nonneg hG0 (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
  constructor <;> linarith [hd.1, hd.2]

end LJCheck
