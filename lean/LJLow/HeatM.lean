import LJLow.HeatC

/-!
# The lower bound for the specific heat of a system

The window which is kept fixed is chosen by averaging; then the variance bound, the estimate for the number of
particles which are not good, and a suitable size of the cells give the lower bound.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LJ.Local LowStatement

/-! ### Windows -/

lemma measurableSet_Anc (ℓ : ℝ) (K : ℕ) (τ : Fin 2 → ℤ) (h : ℝ) : MeasurableSet {z : Plane | Anc ℓ K τ h z} := by
  have e : {z : Plane | Anc ℓ K τ h z} = ⋃ e : Fin 2 → ℤ, ⋂ a : Fin 2, {z : Plane | |z a - 10 * ℓ * (K * e a + τ a)| ≤ h} := by
    ext z; simp [Anc]
  rw [e]
  refine MeasurableSet.iUnion fun e => MeasurableSet.iInter fun a => ?_
  exact (isClosed_le (((continuous_coord a).sub continuous_const).abs) continuous_const).measurableSet

open Classical in
/-- The number of particles in the windows. -/
noncomputable def ancN (ℓ : ℝ) (K : ℕ) {N : ℕ} (τ : Fin 2 → ℤ) (x : Fin N → Plane) : ℝ :=
  ∑ i, if Anc ℓ K τ (4 * ℓ) (x i) then 1 else 0

lemma measurable_ancN (ℓ : ℝ) (K : ℕ) {N : ℕ} (τ : Fin 2 → ℤ) : Measurable (ancN ℓ K τ : (Fin N → Plane) → ℝ) := by
  classical
  unfold ancN
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact Measurable.ite ((measurableSet_Anc ℓ K τ (4 * ℓ)).preimage (measurable_pi_apply i)) measurable_const measurable_const

lemma ancN_nonneg (ℓ : ℝ) (K : ℕ) {N : ℕ} (τ : Fin 2 → ℤ) (x : Fin N → Plane) : 0 ≤ ancN ℓ K τ x := by
  classical
  unfold ancN
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma ancN_le (ℓ : ℝ) (K : ℕ) {N : ℕ} (τ : Fin 2 → ℤ) (x : Fin N → Plane) : ancN ℓ K τ x ≤ N := by
  classical
  unfold ancN
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (le_of_eq (by simp))
  split_ifs <;> norm_num

/-- The translates of the windows. -/
def tauW (K : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) K

lemma card_tau (K : ℕ) : (tauW K).card = K ^ 2 := by
  unfold tauW; rw [Fintype.card_piFinset]; simp

/-- The windows of different translates are disjoint. -/
lemma sum_ancN {ℓ : ℝ} (hℓ : 0 < ℓ) (K : ℕ) {N : ℕ} (x : Fin N → Plane) : ∑ τ ∈ tauW K, ancN ℓ K τ x ≤ N := by
  classical
  unfold ancN
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (le_of_eq (by simp))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices h : ((tauW K).filter fun τ => Anc ℓ K τ (4 * ℓ) (x i)).card ≤ 1 by exact_mod_cast h
  refine Finset.card_le_one.mpr fun τ hτ τ' hτ' => ?_
  obtain ⟨h1, e, he⟩ := Finset.mem_filter.mp hτ
  obtain ⟨h2, e', he'⟩ := Finset.mem_filter.mp hτ'
  funext a
  have t1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp h1 a)
  have t2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp h2 a)
  have h3 := abs_le.mp (he a)
  have h4 := abs_le.mp (he' a)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (K * e a + τ a) - (K * e' a + τ' a) := ⟨_, rfl⟩
  have hd' : (d : ℝ) = (K * e a + τ a) - (K * e' a + τ' a) := by rw [hd]; push_cast; ring
  have h5 : (d : ℝ) < 1 := by
    have : 10 * ℓ * d < 10 * ℓ * 1 := by rw [hd']; linarith [h3.1, h3.2, h4.1, h4.2]
    exact lt_of_mul_lt_mul_left this (by positivity)
  have h6 : (-1 : ℝ) < d := by
    have : 10 * ℓ * (-1) < 10 * ℓ * d := by rw [hd']; linarith [h3.1, h3.2, h4.1, h4.2]
    exact lt_of_mul_lt_mul_left this (by positivity)
  have h7 : d < 1 := by exact_mod_cast h5
  have h8 : -1 < d := by exact_mod_cast h6
  have hd0 : d = 0 := by omega
  rw [hd0] at hd
  have h9 : τ a - τ' a = K * (e' a - e a) := by linarith
  have h10 : e' a - e a = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (K : ℤ) * (e' a - e a) ≤ K * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · have : (K : ℤ) * 1 ≤ K * (e' a - e a) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
  rw [h10, mul_zero] at h9; omega

namespace Sys

/-- The number of released particles. -/
lemma card_Rset {m n ℓ : ℝ} {S : SPair m n ℓ} (hℓ : 0 < ℓ) {N : ℕ} {A : Sys N} {c₀ c : ℝ} (hc₀ : 0 < c₀) {Λ : Set Plane} {U : (Fin N → Plane) → ℝ}
    (H : A.Hyp S c₀ c Λ U) {r₀ K₀ C B ρ : ℝ} {K : ℕ} (hρ : 0 < ρ) (hρℓ : ρ ≤ ℓ)
    (hB : ∀ T : Finset Plane, (∀ z ∈ T, z ∈ Λ ∧ ¬ Metric.closedBall z r₀ ⊆ Λ) →
      (∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → 9 / 10 * ℓ ≤ ‖z - z'‖) → (T.card : ℝ) ≤ B)
    (τ : Fin 2 → ℤ) {Q : Fin N × Fin 2 → ℤ} {x : Fin N → Plane} (hx : x ∈ confs Λ N) (hi : A.Inj x) (hQ : KU ρ (unc Q) x)
    (hC : ∀ T : Finset (Fin N), (∀ i ∈ T, Metric.closedBall (x i) r₀ ⊆ Λ ∧ ¬ A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i) → (T.card : ℝ) ≤ C * (U x - c)) :
    N - ancN ℓ K τ x - (C + c₀⁻¹) * (U x - c) - B ≤ (A.Rset n ℓ r₀ K₀ ρ K τ Λ Q).card := by
  classical
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Finset (Fin N), T₁ = Finset.univ.filter fun i => Anc ℓ K τ (4 * ℓ) (x i) := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : Finset (Fin N), T₂ = Finset.univ.filter fun i => Metric.closedBall (x i) r₀ ⊆ Λ ∧ ¬ A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ T₃ : Finset (Fin N), T₃ = Finset.univ.filter fun i => ¬ HexS ℓ (1 / 50) (range (A.pt x)) (x i) := ⟨_, rfl⟩
  obtain ⟨T₄, hT₄⟩ : ∃ T₄ : Finset (Fin N), T₄ = Finset.univ.filter fun i => HexS ℓ (1 / 50) (range (A.pt x)) (x i) ∧ ¬ Metric.closedBall (x i) r₀ ⊆ Λ := ⟨_, rfl⟩
  have c1 : (T₁.card : ℝ) = ancN ℓ K τ x := by
    unfold ancN; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hT₁]
  have c2 := hC T₂ fun i hi => by rw [hT₂] at hi; exact (Finset.mem_filter.mp hi).2
  have c3 : (T₃.card : ℝ) ≤ c₀⁻¹ * (U x - c) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact H.k2 x hx hi T₃ fun i hi => by rw [hT₃] at hi; exact (Finset.mem_filter.mp hi).2
  have sep : ∀ i ∈ T₄, ∀ i', i ≠ i' → 9 / 10 * ℓ < ‖x i - x i'‖ := fun i h i' hne => by
    rw [hT₄] at h
    have := hex_sep hℓ hi (Finset.mem_filter.mp h).2.1 (j := Sum.inl (i', 0)) fun h => hne (by
      have := congrArg Prod.fst (Sum.inl.inj h); exact this.symm)
    rwa [pt_inl, map_zero, add_zero] at this
  have c4 : (T₄.card : ℝ) ≤ B := by
    have inj : Set.InjOn x T₄ := fun i h i' _ hii => by
      by_contra hne
      have := sep i h i' hne
      rw [hii, sub_self, norm_zero] at this; nlinarith
    rw [← Finset.card_image_of_injOn inj]
    refine hB _ (fun z hz => ?_) fun z hz z' hz' hne => ?_
    · obtain ⟨i, h, rfl⟩ := Finset.mem_image.mp hz
      rw [hT₄] at h
      exact ⟨hx i, (Finset.mem_filter.mp h).2.2⟩
    · obtain ⟨i, h, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i', h', rfl⟩ := Finset.mem_image.mp hz'
      exact (sep i h i' fun h => hne (by rw [h])).le
  have cover : (Finset.univ : Finset (Fin N)) ⊆ A.Rset n ℓ r₀ K₀ ρ K τ Λ Q ∪ (T₁ ∪ (T₂ ∪ (T₃ ∪ T₄))) := fun i _ => by
    by_contra hc
    simp only [Finset.mem_union, not_or, hT₁, hT₂, hT₃, hT₄, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨h0, h1, h2, h3, h4⟩ := hc
    rw [not_not] at h3
    have h5 : Metric.closedBall (x i) r₀ ⊆ Λ := by by_contra h; exact h4 ⟨h3, h⟩
    have h6 : A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i := by by_contra h; exact h2 ⟨h5, h⟩
    refine h0 (mem_Rset.mpr ⟨fun hA => h1 ?_, x, hQ, h6⟩)
    obtain ⟨e, he⟩ := hA
    refine ⟨e, fun a => ?_⟩
    have h7 := (hQ (i, a)).le
    rw [cc_unc] at h7
    have e1 : x i a - 10 * ℓ * (K * e a + τ a) = ρ * (x i a / ρ - Q (i, a)) + (ρ * Q (i, a) - 10 * ℓ * (K * e a + τ a)) := by field_simp; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h8 : |ρ * (x i a / ρ - Q (i, a))| ≤ ℓ := by
      rw [abs_mul, abs_of_pos hρ]
      simp only at h7
      nlinarith [abs_nonneg (x i a / ρ - Q (i, a))]
    linarith [he a]
  have h1 : N ≤ (A.Rset n ℓ r₀ K₀ ρ K τ Λ Q).card + (T₁.card + (T₂.card + (T₃.card + T₄.card))) := by
    have := Finset.card_le_card cover
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine this.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
  have h2 : (N : ℝ) ≤ (A.Rset n ℓ r₀ K₀ ρ K τ Λ Q).card + (T₁.card + (T₂.card + (T₃.card + T₄.card))) := by exact_mod_cast h1
  rw [c1] at h2
  linarith

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

set_option maxHeartbeats 800000 in
/-- **The lower bound for the specific heat of a system.** -/
theorem heat_lower {ℓ : ℝ} (hℓ : 0 < ℓ) (S : SPair m n ℓ) {c₀ : ℝ} (hc₀ : 0 < c₀) {η : ℝ} (hη : 0 < η) : ∃ r₀ β₀ : ℝ, ℓ ≤ r₀ ∧ 1 ≤ β₀ ∧
    ∀ β, β₀ ≤ β → ∀ {N : ℕ} {A : Sys N} {c : ℝ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ}, A.Hyp S c₀ c Λ U → ∀ B : ℝ,
      (∀ T : Finset Plane, (∀ z ∈ T, z ∈ Λ ∧ ¬ Metric.closedBall z r₀ ⊆ Λ) →
        (∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → 9 / 10 * ℓ ≤ ‖z - z'‖) → (T.card : ℝ) ≤ B) →
      (1 - η) * N - B - η * (β * mean β Λ U fun x => U x - c) ≤ β ^ 2 * evar β Λ U := by
  obtain ⟨K, hK⟩ := exists_nat_ge (4 / η + 1)
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < 4 / η := by positivity
    linarith
  have hKn : 1 ≤ K := by exact_mod_cast hK1
  obtain ⟨r₀, K₀, hr₀, hK₀, hcount⟩ := good_count hn S hℓ K
  obtain ⟨C, hC, hcount⟩ := hcount c₀ hc₀
  obtain ⟨C₃, CS, hC₃, hCS, hvar⟩ := varHyp hn hm hℓ S hKn hK₀
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = η / 57600 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = (C + c₀⁻¹) + 8 * C₃ * CS + 4800 * CS / κ := ⟨_, rfl⟩
  have hCt0 : 0 ≤ Ct := by rw [hCt]; positivity
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = 1 + 2000 / ℓ + Ct / η := ⟨_, rfl⟩
  have hs1 : 1 ≤ s₀ := by
    have h1 : 0 < 2000 / ℓ := by positivity
    have h2 : 0 ≤ Ct / η := by positivity
    rw [hs₀]; linarith
  refine ⟨r₀, s₀ ^ 4, hr₀, one_le_pow₀ hs1, fun β hβ {N A c Λ U} H B hB => ?_⟩
  -- the size of the cells
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨s, hs⟩ : ∃ s, s = √√β := ⟨_, rfl⟩
  have hs4 : s ^ 4 = β := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hβ0.le]
  have hss : s₀ ≤ s := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
    have := pow_lt_pow_left₀ hc h0 (show 4 ≠ 0 by norm_num)
    rw [hs4] at this; linarith
  have hs1' : 1 ≤ s := hs1.trans hss
  have s0 : 0 < s := by linarith
  have hsℓ : 2000 / ℓ ≤ s := by
    have h2 : 0 ≤ Ct / η := by positivity
    rw [hs₀] at hss; linarith
  have hsη : Ct / η ≤ s := by
    have h2 : 0 < 2000 / ℓ := by positivity
    rw [hs₀] at hss; linarith
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = s⁻¹ := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; positivity
  have hρℓ : ρ ≤ ℓ / 2000 := by
    rw [hρd, inv_le_comm₀ s0 (by positivity), inv_div]; exact hsℓ
  -- integrability
  have E := H.ens
  have Z0 := E.integral_pos hβ0.le
  have jZ := E.integrable_exp hβ0.le
  have jU := E.integrable_pow hβ0 1
  simp only [pow_one] at jU
  have jA : ∀ τ, IntegrableOn (fun x => ancN ℓ K τ x * Real.exp (-β * U x)) (confs Λ N) := fun τ =>
    int_mul E (measurable_ancN ℓ K τ) (M := N) (fun x => by rw [abs_of_nonneg (ancN_nonneg _ _ _ _)]; exact ancN_le _ _ _ _) jZ
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ x in confs Λ N, Real.exp (-β * U x) := ⟨_, rfl⟩
  rw [← hZ] at Z0
  -- the choice of the windows
  obtain ⟨τ, -, hτ⟩ : ∃ τ ∈ tauW K, ∫ x in confs Λ N, ancN ℓ K τ x * Real.exp (-β * U x) ≤ N * Z / K ^ 2 := by
    have hne : (tauW K).Nonempty := by rw [← Finset.card_pos, card_tau]; positivity
    refine Finset.exists_le_of_sum_le hne ?_
    rw [Finset.sum_const, card_tau, nsmul_eq_mul, ← integral_finsetSum _ fun τ _ => jA τ]
    have e : ((K ^ 2 : ℕ) : ℝ) * (N * Z / K ^ 2) = N * Z := by push_cast; field_simp
    rw [e, hZ, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun τ _ => jA τ) (jZ.const_mul _) fun x => ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_ancN hℓ K x) (Real.exp_pos _).le
  obtain ⟨F, hF⟩ := hvar H hρ hρℓ hr₀ τ
  have main := var_lower E hF hρ hβ0 (by positivity) (by positivity) hCS hκ
  obtain ⟨e, he⟩ : ∃ e, e = mean β Λ U fun x => U x - c := ⟨_, rfl⟩
  have eZ : ∫ x in confs Λ N, (U x - c) * Real.exp (-β * U x) = e * Z := by
    rw [he, mean, ← hZ, div_mul_cancel₀ _ Z0.ne']
  have inj' : ∀ᵐ x ∂volume.restrict (confs Λ N), A.Inj x := by
    rw [ae_restrict_iff' E.measBox]; exact H.inj
  have e0 : 0 ≤ e := by
    have h1 : 0 ≤ ∫ x in confs Λ N, (U x - c) * Real.exp (-β * U x) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [inj', ae_restrict_mem E.measBox] with x hx hxm
      exact mul_nonneg (H.k0 x hxm hx) (Real.exp_pos _).le
    rw [eZ] at h1
    exact nonneg_of_mul_nonneg_left h1 Z0
  -- the number of released particles
  have relb : N - N / K ^ 2 - (C + c₀⁻¹) * e - B ≤ mean β Λ U (rel ρ F (A.Rset n ℓ r₀ K₀ ρ K τ Λ)) := by
    unfold mean
    rw [← hZ, le_div_iff₀ Z0]
    have jr : IntegrableOn (fun x => rel ρ F (A.Rset n ℓ r₀ K₀ ρ K τ Λ) x * Real.exp (-β * U x)) (confs Λ N) := by
      refine Integrable.mono' (jZ.const_mul N) ((measurable_rel.mul (E.mU.const_mul _).exp).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem E.measBox] with x hx
      rw [norm_mul, Real.norm_of_nonneg (rel_nonneg x), Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (rel_le hF hx) (Real.exp_pos _).le
    have h1 : ∫ x in confs Λ N, (N * Real.exp (-β * U x) - ancN ℓ K τ x * Real.exp (-β * U x) -
        (C + c₀⁻¹) * ((U x - c) * Real.exp (-β * U x)) - B * Real.exp (-β * U x)) ≤
        ∫ x in confs Λ N, rel ρ F (A.Rset n ℓ r₀ K₀ ρ K τ Λ) x * Real.exp (-β * U x) := by
      refine integral_mono_ae ((((jZ.const_mul _).sub' (jA τ)).sub' (jU.const_mul _)).sub' (jZ.const_mul _)) jr ?_
      filter_upwards [inj', ae_restrict_mem E.measBox] with x hx hxm
      have h2 := le_rel hF hxm (m := N - ancN ℓ K τ x - (C + c₀⁻¹) * (U x - c) - B) fun Q hQ =>
        card_Rset hℓ hc₀ H hρ (by linarith) hB τ hxm hx hQ fun T hT => hcount H x hxm hx T hT
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-β * U x)).le
      refine le_trans (le_of_eq ?_) h3
      ring
    rw [integral_sub (((jZ.const_mul _).sub' (jA τ)).sub' (jU.const_mul _)) (jZ.const_mul _),
      integral_sub ((jZ.const_mul _).sub' (jA τ)) (jU.const_mul _), integral_sub (jZ.const_mul _) (jA τ),
      integral_const_mul, integral_const_mul, integral_const_mul, ← hZ, eZ] at h1
    refine le_trans ?_ h1
    have h4 : (N - N / K ^ 2 - (C + c₀⁻¹) * e - B : ℝ) * Z = N * Z - N * Z / K ^ 2 - (C + c₀⁻¹) * (e * Z) - B * Z := by ring
    rw [h4]; linarith
  -- the constants
  rw [← he] at main ⊢
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have k1 : (N : ℝ) / K ^ 2 ≤ η / 4 * N := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 / η ≤ K := by linarith
    rw [div_le_iff₀ hη] at h1
    have h2 : (4 : ℝ) ≤ K ^ 2 * η := by nlinarith
    nlinarith
  have k2 : 14400 * κ * N = η / 4 * N := by rw [hκd]; ring
  have k3 : (C + c₀⁻¹) * e + 2 * ((4 * β * (C₃ * ρ) + 2400 / (κ * ρ ^ 2)) * CS) * e ≤ η * (β * e) := by
    have h1 : 0 ≤ β * e := by positivity
    have a1 : e ≤ s⁻¹ * (β * e) := by
      rw [← hs4]
      have : s⁻¹ * (s ^ 4 * e) = s ^ 3 * e := by field_simp
      rw [this]
      exact le_mul_of_one_le_left e0 (one_le_pow₀ hs1')
    have a2 : 2400 / (κ * ρ ^ 2) * e ≤ 2400 / κ * (s⁻¹ * (β * e)) := by
      rw [← hs4, hρd]
      have h2 : 2400 / (κ * s⁻¹ ^ 2) * e = 2400 / κ * (s ^ 2 * e) := by field_simp
      have h3 : s⁻¹ * (s ^ 4 * e) = s ^ 3 * e := by field_simp
      rw [h2, h3]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ e0) (by positivity)
      exact pow_le_pow_right₀ hs1' (by norm_num)
    have a3 : 4 * β * (C₃ * ρ) * e = 4 * C₃ * (s⁻¹ * (β * e)) := by rw [hρd]; ring
    have h4 : (C + c₀⁻¹) * e + 2 * ((4 * β * (C₃ * ρ) + 2400 / (κ * ρ ^ 2)) * CS) * e ≤ Ct * (s⁻¹ * (β * e)) := by
      have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ C + c₀⁻¹ by positivity)
      have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * CS by positivity)
      calc (C + c₀⁻¹) * e + 2 * ((4 * β * (C₃ * ρ) + 2400 / (κ * ρ ^ 2)) * CS) * e
          = (C + c₀⁻¹) * e + 2 * CS * (4 * β * (C₃ * ρ) * e) + 2 * CS * (2400 / (κ * ρ ^ 2) * e) := by ring
        _ ≤ (C + c₀⁻¹) * (s⁻¹ * (β * e)) + 2 * CS * (4 * C₃ * (s⁻¹ * (β * e))) + 2 * CS * (2400 / κ * (s⁻¹ * (β * e))) := by
            rw [a3]; linarith
        _ = _ := by rw [hCt]; ring
    refine h4.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h1
    rw [div_le_iff₀ hη] at hsη
    rw [← div_eq_mul_inv, div_le_iff₀ s0]; linarith
  have k4 : 0 ≤ η * N := by positivity
  linarith

end Sys

end LJ.Low