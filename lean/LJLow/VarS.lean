import LJLow.Cut
import LJLow.Dil

/-!
# The variance inequality for one slice

Particles `u i`, `i : σ`, in small cells, with the density `∏ qc² · e^{-tΦ}`.  A dilation about the mean `c` of this density has the
Jacobian `s^{2 #σ}`; the linear part of the change of the energy has mean zero.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (ρ : ℝ) (P : σ → Fin 2 → ℤ)

/-- The scaled coordinates relative to the label. -/
noncomputable def cc (u : σ → Plane) (k : σ × Fin 2) : ℝ := u k.1 k.2 / ρ - P k.1 k.2

/-- The open cell. -/
def KU (u : σ → Plane) : Prop := ∀ k, |cc ρ P u k| < 1

/-- The product of the cutoffs. -/
noncomputable def bump (u : σ → Plane) : ℝ := ∏ k, qc (cc ρ P u k) ^ 2

open Classical in
/-- The products in which one factor is replaced by the indicator function of the cell. -/
noncomputable def bad (u : σ → Plane) : ℝ :=
  ∑ k, if |cc ρ P u k| < 1 then ∏ l ∈ Finset.univ.erase k, qc (cc ρ P u l) ^ 2 else 0

variable {ρ P}

lemma continuous_cc (k : σ × Fin 2) : Continuous fun u : σ → Plane => cc ρ P u k := by
  unfold cc
  exact (((continuous_coord k.2).comp (continuous_apply k.1)).div_const _).sub continuous_const

lemma bump_nonneg (u : σ → Plane) : 0 ≤ bump ρ P u := Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma sqq_le (z : ℝ) : qc z ^ 2 ≤ 1 := pow_le_one₀ (qq_nonneg z) (qq_le_one z)

lemma bump_le_one (u : σ → Plane) : bump ρ P u ≤ 1 := Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => sqq_le _

lemma bump_zero {u : σ → Plane} (h : ¬ KU ρ P u) : bump ρ P u = 0 := by
  unfold KU at h; push Not at h
  obtain ⟨k, hk⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [qq_of_not hk]; ring)

lemma continuous_bump : Continuous (bump ρ P : (σ → Plane) → ℝ) :=
  continuous_finsetProd _ fun k _ => (continuous_qq.comp (continuous_cc k)).pow 2

lemma bad_nonneg (u : σ → Plane) : 0 ≤ bad ρ P u := Finset.sum_nonneg fun k _ => by
  split_ifs
  · exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

lemma bad_le (u : σ → Plane) : bad ρ P u ≤ 2 * Fintype.card σ := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (le_of_eq ?_)
  · split_ifs
    · exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => sqq_le _
    · exact zero_le_one
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring

lemma bad_zero {u : σ → Plane} (h : ¬ KU ρ P u) : bad ρ P u = 0 := by
  unfold KU at h; push Not at h
  obtain ⟨k, hk⟩ := h
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · have hjk : k ≠ j := fun e => by rw [e] at hk; linarith
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩) (by rw [qq_of_not hk]; ring)
  · rfl

lemma isOpen_KK : IsOpen {u : σ → Plane | KU ρ P u} := by
  have : {u : σ → Plane | KU ρ P u} = ⋂ k, {u | |cc ρ P u k| < 1} := by ext u; simp [KU]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_cc k).abs continuous_const

lemma measurable_bad : Measurable (bad ρ P : (σ → Plane) → ℝ) := by
  unfold bad
  refine Finset.measurable_fun_sum _ fun k _ => Measurable.ite ?_ ?_ measurable_const
  · exact (isOpen_lt (continuous_cc k).abs continuous_const).measurableSet
  · exact (continuous_finsetProd _ fun l _ => (continuous_qq.comp (continuous_cc l)).pow 2).measurable

/-- The centre of the cell. -/
noncomputable def ctr (ρ : ℝ) (P : σ → Fin 2 → ℤ) : σ → Plane := fun i => WithLp.toLp 2 fun a => ρ * P i a

lemma cc_ctr (hρ : 0 < ρ) (k : σ × Fin 2) : cc ρ P (ctr ρ P) k = 0 := by
  unfold cc ctr; simp only []; field_simp; ring

lemma KK_bounded (hρ : 0 < ρ) : Bornology.IsBounded {u : σ → Plane | KU ρ P u} := by
  rw [Metric.isBounded_iff_subset_closedBall (ctr ρ P)]
  refine ⟨2 * ρ, fun u hu => ?_⟩
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : ∀ a, |(u i - ctr ρ P i) a| ≤ ρ := fun a => by
    have h2 := (hu (i, a)).le
    have h3 : (u i - ctr ρ P i) a = ρ * cc ρ P u (i, a) := by
      unfold cc ctr; simp only [PiLp.sub_apply]; field_simp
    rw [h3, abs_mul, abs_of_pos hρ]; exact mul_le_of_le_one_right hρ.le h2
  have h4 : ‖u i - ctr ρ P i‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
    rw [norm_two]
    have h5 := h1 0
    have h6 := h1 1
    rw [← sq_abs, ← sq_abs ((u i - ctr ρ P i) 1)]
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    have h8 := pow_le_pow_left₀ (abs_nonneg _) h6 2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4

lemma KK_volume (hρ : 0 < ρ) : volume {u : σ → Plane | KU ρ P u} ≠ ⊤ := (KK_bounded hρ).measure_lt_top.ne

lemma KK_volume_pos (hρ : 0 < ρ) : 0 < volume {u : σ → Plane | KU ρ P u} :=
  isOpen_KK.measure_pos volume ⟨ctr ρ P, fun k => by rw [cc_ctr hρ]; norm_num⟩

/-- Bounded measurable functions with support in the cell are integrable. -/
lemma intK (hρ : 0 < ρ) {g : (σ → Plane) → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ u, KU ρ P u → |g u| ≤ M)
    (h0 : ∀ u, ¬ KU ρ P u → g u = 0) : Integrable g := by
  have h1 : IntegrableOn g {u | KU ρ P u} := by
    refine Measure.integrableOn_of_bounded (KK_volume hρ) hg.aestronglyMeasurable (M := M) ?_
    exact (ae_restrict_iff' isOpen_KK.measurableSet).mpr (ae_of_all _ fun u hu => hM u hu)
  exact (integrableOn_iff_integrable_of_support_subset fun u hu => by
    by_contra hc; exact hu (h0 u hc)).mp h1

end

/-! ### Elementary inequalities -/

lemma prod_cut {κ : Type*} [DecidableEq κ] (s : Finset κ) {x X e : κ → ℝ} (hx : ∀ k ∈ s, 0 ≤ x k) (hX : ∀ k ∈ s, 0 ≤ X k)
    (he : ∀ k ∈ s, 0 ≤ e k) (h : ∀ k ∈ s, x k ≤ X k + e k) :
    ∏ k ∈ s, x k ≤ ∏ k ∈ s, X k + ∑ k ∈ s, e k * ∏ l ∈ s.erase k, x l := by
  -- we may replace `X` by the minimum of `X` and `x`
  have key : ∏ k ∈ s, x k ≤ ∏ k ∈ s, min (X k) (x k) + ∑ k ∈ s, e k * ∏ l ∈ s.erase k, x l := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ih' := ih (fun k hk => hx k (Finset.mem_insert_of_mem hk)) (fun k hk => hX k (Finset.mem_insert_of_mem hk))
        (fun k hk => he k (Finset.mem_insert_of_mem hk)) (fun k hk => h k (Finset.mem_insert_of_mem hk))
      have ha0 := hx a (Finset.mem_insert_self a s)
      have hA0 := hX a (Finset.mem_insert_self a s)
      have hea := he a (Finset.mem_insert_self a s)
      have hxa := h a (Finset.mem_insert_self a s)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      have e1 : ∑ k ∈ s, e k * ∏ l ∈ (insert a s).erase k, x l = x a * ∑ k ∈ s, e k * ∏ l ∈ s.erase k, x l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hak : a ≠ k := fun h => ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hak, Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h)]
        ring
      rw [e1]
      have p0 : 0 ≤ ∏ k ∈ s, min (X k) (x k) := Finset.prod_nonneg fun k hk =>
        le_min (hX k (Finset.mem_insert_of_mem hk)) (hx k (Finset.mem_insert_of_mem hk))
      have p1 : ∏ k ∈ s, min (X k) (x k) ≤ ∏ k ∈ s, x k := Finset.prod_le_prod₀ (fun k hk =>
        le_min (hX k (Finset.mem_insert_of_mem hk)) (hx k (Finset.mem_insert_of_mem hk))) fun k _ => min_le_right _ _
      have m1 : x a - min (X a) (x a) ≤ e a := by
        rcases min_choice (X a) (x a) with h2 | h2 <;> rw [h2] <;> linarith
      have m2 := mul_le_mul_of_nonneg_left ih' ha0
      have m3 := mul_le_mul m1 p1 p0 hea
      nlinarith
  refine key.trans (add_le_add ?_ le_rfl)
  exact Finset.prod_le_prod₀ (fun k hk => le_min (hX k hk) (hx k hk)) fun k _ => min_le_left _ _

lemma PQ.pqi_mem {ε p q : ℝ} (h : PQ ε p q) (h4 : ε ≤ 1 / 4) : |p⁻¹ + q⁻¹ - 2| ≤ 8 * ε ^ 2 := by
  have hε := h.e0
  have l0 := h.lam_nonneg
  have l1 := h.lam_le
  have hp1 := h.p_le
  have hp2 := h.p_ge
  have hq1 := h.q_ge
  have hq2 := h.q_le
  have e : p⁻¹ + q⁻¹ - 2 = ((p + q - 2) - ε * (p - q) + 2 * ε ^ 2) / (1 - ε ^ 2) := by
    have h1 : p⁻¹ = p / (1 + ε) := by rw [← h.hp]; field_simp [h.p0.ne']
    have h2 : q⁻¹ = q / (1 - ε) := by rw [← h.hq]; field_simp [h.q0.ne']
    have h3 : (1 : ℝ) + ε ≠ 0 := by linarith
    have h5 : (1 : ℝ) - ε ≠ 0 := by linarith
    have h6 : (1 : ℝ) - ε ^ 2 = (1 + ε) * (1 - ε) := by ring
    rw [h1, h2, h6]; field_simp; ring
  have h7 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have h8 : 0 < 1 - ε ^ 2 := by linarith
  have h9 : 0 ≤ ε * (p - q) := mul_nonneg hε.le (by linarith)
  have h10 : ε * (p - q) ≤ 2 * ε ^ 2 := by nlinarith
  rw [e, abs_div, abs_of_pos h8, div_le_iff₀ h8, abs_le]
  constructor <;> nlinarith

lemma PQ.jac {ε p q : ℝ} (h : PQ ε p q) (N : ℕ) : 1 + ε ^ 2 * N / 2 ≤ ((p * q) ^ N)⁻¹ := by
  have h0 := mul_pos h.p0 h.q0
  have h1 : (p * q) ^ 2 = 1 - ε ^ 2 := by rw [mul_pow, h.hp, h.hq]; ring
  have h2 : 1 + ε ^ 2 / 2 ≤ (p * q)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) h0, ← one_div, le_div_iff₀ (by positivity)]
    have h3 : (p * q * (1 + ε ^ 2 / 2)) ^ 2 ≤ 1 := by
      rw [mul_pow, h1]
      nlinarith [sq_nonneg (ε ^ 2), sq_nonneg ε, mul_nonneg (sq_nonneg ε) (sq_nonneg (ε ^ 2))]
    nlinarith [mul_pos h0 (show 0 < 1 + ε ^ 2 / 2 by positivity)]
  rw [← inv_pow]
  have h3 := one_add_mul_le_pow (show -2 ≤ ε ^ 2 / 2 by nlinarith [sq_nonneg ε]) N
  calc 1 + ε ^ 2 * N / 2 = 1 + N * (ε ^ 2 / 2) := by ring
    _ ≤ _ := h3
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 N

/-- The change of variables. -/
lemma integral_dil {σ : Type*} [Fintype σ] (g : (σ → Plane) → ℝ) (c : σ → Plane) {p : ℝ} (hp : 0 < p) :
    ∫ u, g (c + p⁻¹ • (u - c)) = (p ^ Fintype.card σ) ^ 2 * ∫ u, g u := by
  have h1 : ∀ u : σ → Plane, c + p⁻¹ • (u - c) = p⁻¹ • u + (c - p⁻¹ • c) := fun u => by rw [smul_sub]; abel
  simp_rw [h1]
  rw [Measure.integral_comp_smul volume (fun u => g (u + (c - p⁻¹ • c))) p⁻¹, integral_add_right_eq_self,
    Module.finrank_pi_fintype]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [abs_of_pos (by positivity), inv_pow, inv_inv, pow_mul]

lemma integrable_dil {σ : Type*} [Fintype σ] {g : (σ → Plane) → ℝ} (hg : Integrable g) (c : σ → Plane) {p : ℝ} (hp : 0 < p) :
    Integrable fun u => g (c + p⁻¹ • (u - c)) := by
  have h1 : ∀ u : σ → Plane, c + p⁻¹ • (u - c) = p⁻¹ • u + (c - p⁻¹ • c) := fun u => by rw [smul_sub]; abel
  simp_rw [h1]
  exact (hg.comp_add_right (c - p⁻¹ • c)).comp_smul (inv_pos.mpr hp).ne'

end LJ.Low