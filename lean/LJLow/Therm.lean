import LJLow.StatementThermo

/-!
# Canonical ensembles

`LZ β = log Z(β) + β c`.  Two-sided bounds for `LZ` at the inverse temperatures `β` and `(1 ± t) β` give the
mean energy (Lemma "convex" of the paper), by Jensen's inequality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

/-- The standing assumptions on an ensemble of `N` particles in `Λ` with energy `U`; the energy is measured from
the value `c`. -/
structure Ens (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) (c : ℝ) : Prop where
  meas : MeasurableSet Λ
  fin : volume Λ ≠ ∞
  pos : volume Λ ≠ 0
  mU : Measurable U
  lb : ∃ K : ℝ, ∀ᵐ x ∂volume.restrict (confs Λ N), c - K ≤ U x

/-- `log Z + β c`. -/
noncomputable def LZ (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) (c β : ℝ) : ℝ :=
  Real.log (partition β Λ U) + β * c

lemma confs_eq_pi (Λ : Set Plane) (N : ℕ) : confs Λ N = univ.pi fun _ => Λ := by ext x; simp [confs]

lemma volume_confs (Λ : Set Plane) (N : ℕ) : volume (confs Λ N) = volume Λ ^ N := by
  rw [confs_eq_pi, volume_pi_pi]; simp

lemma beta_free {β : ℝ} (hβ : β ≠ 0) (Λ : Set Plane) {N : ℕ} (U : (Fin N → Plane) → ℝ) (c : ℝ) :
    β * freeEnergy β Λ U - β * c = -LZ Λ U c β := by
  unfold freeEnergy LZ; field_simp; ring

namespace Ens
variable {Λ : Set Plane} {N : ℕ} {U : (Fin N → Plane) → ℝ} {c : ℝ} (h : Ens Λ U c)

include h

lemma measBox : MeasurableSet (confs Λ N) := by
  rw [confs_eq_pi]; exact MeasurableSet.univ_pi fun _ => h.meas

lemma volBox : volume (confs Λ N) ≠ ∞ := by rw [volume_confs]; exact ENNReal.pow_ne_top h.fin

lemma volBox_ne : volume (confs Λ N) ≠ 0 := by rw [volume_confs]; exact pow_ne_zero _ h.pos

lemma integrable_exp {β : ℝ} (hβ : 0 ≤ β) : IntegrableOn (fun x => Real.exp (-β * U x)) (confs Λ N) := by
  obtain ⟨K, hK⟩ := h.lb
  have hc : IntegrableOn (fun _ : Fin N → Plane => Real.exp (-β * (c - K))) (confs Λ N) :=
    integrableOn_const h.volBox
  refine Integrable.mono' hc ((h.mU.const_mul _).exp.aestronglyMeasurable) ?_
  filter_upwards [hK] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma integral_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < ∫ x in confs Λ N, Real.exp (-β * U x) := by
  refine (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) (h.integrable_exp hβ)).mpr ?_
  have : Function.support (fun x => Real.exp (-β * U x)) = univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [this, Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.mpr h.volBox_ne

lemma partition_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < partition β Λ U := by
  have := h.integral_pos hβ
  unfold partition
  positivity

/-- Bounds for `LZ` from bounds for lower integrals. -/
lemma lintegral_eq {β : ℝ} (hβ : 0 ≤ β) :
    (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-β * (U x - c))) =
      ENNReal.ofReal (Real.exp (LZ Λ U c β)) := by
  have h1 : ∀ x, ENNReal.ofReal (Real.exp (-β * (U x - c))) =
      ENNReal.ofReal (Real.exp (β * c)) * ENNReal.ofReal (Real.exp (-β * U x)) := fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp hβ) (ae_of_all _ fun x => (Real.exp_pos _).le)]
  unfold LZ
  rw [Real.exp_add, Real.exp_log (h.partition_pos hβ), partition,
    ENNReal.ofReal_mul (by positivity [h.integral_pos hβ, h.partition_pos hβ]),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  ring

lemma LZ_le {β B : ℝ} (hβ : 0 ≤ β)
    (h1 : (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-β * (U x - c))) ≤
      ENNReal.ofReal (Real.exp B)) : LZ Λ U c β ≤ B := by
  rw [h.lintegral_eq hβ, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
  exact Real.exp_le_exp.mp h1

lemma le_LZ {β B : ℝ} (hβ : 0 ≤ β)
    (h1 : ENNReal.ofReal (Real.exp B) ≤
      (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in confs Λ N, ENNReal.ofReal (Real.exp (-β * (U x - c)))) : B ≤ LZ Λ U c β := by
  rw [h.lintegral_eq hβ, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
  exact Real.exp_le_exp.mp h1

/-- Polynomials times the density are integrable. -/
lemma integrable_pow {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    IntegrableOn (fun x => (U x - c) ^ k * Real.exp (-β * U x)) (confs Λ N) := by
  obtain ⟨K, hK⟩ := h.lb
  have hK' : ∀ᵐ x ∂volume.restrict (confs Λ N), -|K| ≤ U x - c := by
    filter_upwards [hK] with x hx
    linarith [le_abs_self K]
  have h2 : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, -|K| ≤ y → |y| ^ k * Real.exp (-β * y) ≤ B := by
    have ht : Tendsto (fun y : ℝ => y ^ k * Real.exp (-β * y)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) β hβ
      simpa [Real.rpow_natCast] using this
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -|K|) (b := max M 0)).exists_bound_of_continuousOn
      (f := fun y : ℝ => |y| ^ k * Real.exp (-β * y)) (by fun_prop)
    refine ⟨max B 1, le_max_of_le_right zero_le_one, fun y hy => ?_⟩
    rcases le_total y (max M 0) with h3 | h3
    · exact ((le_abs_self _).trans (hB y ⟨hy, h3⟩)).trans (le_max_left _ _)
    · have h4 := hM y ((le_max_left _ _).trans h3)
      rw [abs_of_nonneg ((le_max_right _ _).trans h3)]
      exact h4.le.trans (le_max_right _ _)
  obtain ⟨B, hB0, hB⟩ := h2
  have hc : IntegrableOn (fun _ : Fin N → Plane => B * Real.exp (-β * c)) (confs Λ N) := integrableOn_const h.volBox
  refine Integrable.mono' hc ((((h.mU.sub_const _).pow_const k).mul (h.mU.const_mul _).exp).aestronglyMeasurable) ?_
  filter_upwards [hK'] with x hx
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, Real.norm_eq_abs]
  have e : Real.exp (-β * U x) = Real.exp (-β * (U x - c)) * Real.exp (-β * c) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB _ hx) (Real.exp_pos _).le

lemma mean_sub {β : ℝ} (hβ : 0 < β) : mean β Λ U (fun x => U x - c) = mean β Λ U U - c := by
  have h1 := h.integral_pos hβ.le
  have h2 := h.integrable_pow hβ 1
  simp only [pow_one] at h2
  have h3 : (fun x => U x * Real.exp (-β * U x)) = fun x => (U x - c) * Real.exp (-β * U x) + c * Real.exp (-β * U x) := by
    funext x; ring
  unfold mean
  rw [h3, integral_add h2 ((h.integrable_exp hβ.le).const_mul c), integral_const_mul, add_div,
    mul_div_assoc, div_self h1.ne', mul_one, add_sub_cancel_right]

/-- **Jensen's inequality for two temperatures.** -/
lemma jensen {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    LZ Λ U c β - (γ - β) * mean β Λ U (fun x => U x - c) ≤ LZ Λ U c γ := by
  have h1 := h.integral_pos hβ.le
  have h2 := h.integral_pos hγ
  have hi := h.integrable_pow hβ 1
  simp only [pow_one] at hi
  set E := mean β Λ U (fun x => U x - c) with hE
  have hE1 : ∫ x in confs Λ N, (U x - c) * Real.exp (-β * U x) = E * ∫ x in confs Λ N, Real.exp (-β * U x) := by
    rw [hE, mean, div_mul_cancel₀ _ h1.ne']
  have h3 : Real.exp (-(γ - β) * (E + c)) * ∫ x in confs Λ N, Real.exp (-β * U x) ≤
      ∫ x in confs Λ N, Real.exp (-γ * U x) := by
    have h4 : ∀ x, Real.exp (-(γ - β) * (E + c)) * ((1 + (γ - β) * E) * Real.exp (-β * U x) -
        (γ - β) * ((U x - c) * Real.exp (-β * U x))) ≤ Real.exp (-γ * U x) := fun x => by
      have h5 := Real.add_one_le_exp (-(γ - β) * (U x - c - E))
      have h6 : Real.exp (-γ * U x) = Real.exp (-(γ - β) * (E + c)) * (Real.exp (-(γ - β) * (U x - c - E)) *
          Real.exp (-β * U x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
      ring
    have hi1 := (h.integrable_exp hβ.le).const_mul (1 + (γ - β) * E)
    have hi2 := hi.const_mul (γ - β)
    have h7 := integral_mono ((hi1.sub hi2).const_mul (Real.exp (-(γ - β) * (E + c)))) (h.integrable_exp hγ) h4
    refine le_trans (le_of_eq ?_) h7
    simp only [Pi.sub_apply]
    rw [integral_const_mul, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hE1]
    ring
  have hf : (0 : ℝ) < (N.factorial : ℝ)⁻¹ := by positivity
  have h5 := Real.log_le_log (mul_pos (Real.exp_pos _) h1) h3
  rw [Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_exp] at h5
  unfold LZ partition
  rw [Real.log_mul hf.ne' h1.ne', Real.log_mul hf.ne' h2.ne']
  linarith

/-- **Equipartition from bounds for the free energy.** -/
lemma equip (hN : 0 < N) {β t η θ : ℝ} (hβ : 0 < β) (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (h0 : |LZ Λ U c β + N * Real.log β + N * θ| ≤ η * N)
    (h1 : |LZ Λ U c ((1 + t) * β) + N * Real.log ((1 + t) * β) + N * θ| ≤ η * N)
    (h2 : |LZ Λ U c ((1 - t) * β) + N * Real.log ((1 - t) * β) + N * θ| ≤ η * N) :
    |β * mean β Λ U (fun x => U x - c) - N| ≤ (2 * t + 2 * η / t) * N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have j1 := h.jensen hβ (γ := (1 + t) * β) (by positivity)
  have j2 := h.jensen hβ (γ := (1 - t) * β) (mul_nonneg (by linarith) hβ.le)
  set E := mean β Λ U (fun x => U x - c)
  have l1 : Real.log ((1 + t) * β) = Real.log (1 + t) + Real.log β := Real.log_mul (by positivity) hβ.ne'
  have l2 : Real.log ((1 - t) * β) = Real.log (1 - t) + Real.log β :=
    Real.log_mul (by linarith [show (0 : ℝ) < 1 - t by linarith] : (1 : ℝ) - t ≠ 0 ) hβ.ne'
  rw [l1] at h1
  rw [l2] at h2
  have m1 : t * (1 - t) ≤ Real.log (1 + t) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + t by positivity)
    refine le_trans ?_ this
    have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos ht 3]
  have m2 : -(t * (1 + 2 * t)) ≤ Real.log (1 - t) := by
    have h3 : (0 : ℝ) < 1 - t := by linarith
    have := Real.one_sub_inv_le_log_of_pos h3
    refine le_trans ?_ this
    have e : 1 - (1 - t)⁻¹ = -(t / (1 - t)) := by field_simp; ring
    rw [e, neg_le_neg_iff, div_le_iff₀ h3]
    nlinarith [pow_pos ht 2]
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have n1 := mul_le_mul_of_nonneg_left m1 hN'.le
  have n2 := mul_le_mul_of_nonneg_left m2 hN'.le
  have e1 : t * (β * E) ≥ N * (t * (1 - t)) - 2 * (η * N) := by linarith [a0.1, a1.2]
  have e2 : t * (β * E) ≤ N * (t * (1 + 2 * t)) + 2 * (η * N) := by linarith [a0.2, a2.1, a0.1, a2.2]
  have key : ∀ y, t * y ≤ t * ((2 * t + 2 * η / t) * N) → y ≤ (2 * t + 2 * η / t) * N := fun y hy =>
    le_of_mul_le_mul_left hy ht
  have e3 : t * ((2 * t + 2 * η / t) * N) = 2 * t ^ 2 * N + 2 * (η * N) := by field_simp
  have p1 : 0 ≤ t ^ 2 * N := by positivity
  rw [abs_le]
  constructor
  · refine neg_le_of_neg_le (key _ ?_)
    rw [e3]; nlinarith
  · refine key _ ?_
    rw [e3]; nlinarith

end Ens

end LJ.Low