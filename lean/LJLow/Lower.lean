import LJLow.Second

/-!
# Lower bounds for the partition functions of small displacements

`frozen_lower` and `free_lower` bound the integrals of `e^{-β (E(crystal + u) - E(crystal))}` over the
displacements `|u| ≤ b^(-23)` from below, for the frozen and for the free energy.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ

lemma measurable_V (m n : ℝ) : Measurable (Gen.V m n) := by unfold Gen.V; fun_prop

/-- Pointwise sums of countably many measurable functions. -/
lemma measurable_tsum_real {α β : Type*} [MeasurableSpace α] [Countable β] {f : β → α → ℝ}
    (hf : ∀ b, Measurable (f b)) (hs : ∀ x, Summable fun b => f b x) : Measurable fun x => ∑' b, f b x := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset β)) (f := fun s x => ∑ b ∈ s, f b x)
    (fun s => Finset.measurable_sum _ fun b _ => hf b) ?_
  rw [tendsto_pi_nhds]
  exact fun x => (hs x).hasSum

lemma measurable_HF (m n : ℝ) {ι : Type} [Fintype ι] : Measurable fun x : ι → Plane => HF m n x := by
  unfold HF
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_) _
  exact (measurable_V m n).comp ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm

lemma measurable_HB {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (S : Finset Site) {ι : Type} [Fintype ι] :
    Measurable fun x : ι → Plane => HB m n ℓ S x := by
  unfold HB
  refine (measurable_HF m n).add (Finset.measurable_sum _ fun i _ => ?_)
  have h : Measurable fun z : Plane => ∑' p : {p : Site // p ∉ S}, Gen.V m n ‖z - triPoint ℓ p.1‖ :=
    measurable_tsum_real (fun p => (measurable_V m n).comp (measurable_id.sub_const _).norm)
      fun z => (summable_V hn hm hℓ z).subtype _
  exact h.comp (measurable_pi_apply i)

lemma pow_omega {b : ℝ} (hb : 1 ≤ b) : b ^ 60 * ((b ^ 23)⁻¹) ^ 3 ≤ b⁻¹ := by
  have hb0 : 0 < b := by linarith
  have h1 : b ^ 60 * ((b ^ 23)⁻¹) ^ 3 = (b ^ 9)⁻¹ := by field_simp
  rw [h1]
  exact inv_anti₀ hb0 (le_self_pow₀ hb (by norm_num))

section
variable {m n ℓ : ℝ} (S : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

include S hn hm hℓ

/-- Assembly: an energy with a bound for the second difference. -/
lemma lower_of_second {η : ℝ} (hη : 0 < η) : ∃ (C r b₁ : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ (A : Finset Site)
    (U : (A → Plane) → ℝ) (e : ℝ), Measurable U →
    (∀ u : A → Plane, (∀ i, ‖u i‖ ≤ (b ^ 23)⁻¹) → U u + U (-u) ≤ qS m n ℓ A u + e) →
    ENNReal.ofReal (Real.exp (-(A.card * (60 * Real.log b + (thL m n ℓ + η))) - C * (bdr ℓ r A).card - b ^ 60 / 2 * e)) ≤
      ∫⁻ u in {u : A → Plane | ∀ i, u i ∈ Dr ((b ^ 23)⁻¹)}, ENNReal.ofReal (Real.exp (-b ^ 60 * U u)) := by
  classical
  obtain ⟨C, r, b₁, hC, hr, hb₁, h⟩ := quad_lower S hn hm hℓ hη
  refine ⟨C, r, b₁, hC, hr, hb₁, fun b hb A U e hU hq => ?_⟩
  have hb0 : 0 < b := by linarith
  have h1 := flip_lower (measurableSet_Dr ((b ^ 23)⁻¹)) (fun v hv => neg_Dr v hv) (Q := fun u => qS m n ℓ A u + e) hU
    (pow_pos hb0 60).le fun u hu => hq u fun i => mem_Dr.mp (hu i)
  refine le_trans ?_ h1
  have h2 : ∀ u : A → Plane, ENNReal.ofReal (Real.exp (-(b ^ 60 / 2) * (qS m n ℓ A u + e))) =
      ENNReal.ofReal (Real.exp (-(b ^ 60 / 2 * e))) *
        ENNReal.ofReal (Real.exp (-(b ^ 60 / 2) * (co u ⬝ᵥ tmz (dynK m n ℓ) (Subtype.val : A → Site) *ᵥ co u))) := fun u => by
    rw [qS_eq hn hm hℓ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (h b hb A) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- **The lower bound for frozen boundary conditions.** -/
theorem frozen_lower {η : ℝ} (hη : 0 < η) : ∃ (C r b₁ : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ A : Finset Site,
    ENNReal.ofReal (Real.exp (-(A.card * (60 * Real.log b + (thL m n ℓ + η))) - C * (bdr ℓ r A).card)) ≤
      ∫⁻ u in {u : A → Plane | ∀ i, u i ∈ Dr ((b ^ 23)⁻¹)},
        ENNReal.ofReal (Real.exp (-b ^ 60 * (HB m n ℓ A (sites ℓ A + u) - HB m n ℓ A (sites ℓ A)))) := by
  obtain ⟨C, r, b₁, hC, hr, hb₁, h⟩ := lower_of_second S hn hm hℓ (half_pos hη)
  obtain ⟨C₁, hC₁, h1⟩ := frozen_second hn hm hℓ
  refine ⟨C, r, b₁ + 16 / ℓ + C₁ / η, hC, hr, by
    have : 0 ≤ 16 / ℓ + C₁ / η := by positivity
    linarith, fun b hb A => ?_⟩
  have e1 : 0 < 16 / ℓ := by positivity
  have e2 : 0 ≤ C₁ / η := by positivity
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hω : (b ^ 23)⁻¹ ≤ ℓ / 16 := by
    have h2 : 16 / ℓ ≤ b ^ 23 := by
      have : b ≤ b ^ 23 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc (b ^ 23)⁻¹ ≤ (16 / ℓ)⁻¹ := inv_anti₀ e1 h2
      _ = ℓ / 16 := inv_div _ _
  have h2 := h b (by linarith) A (fun u => HB m n ℓ A (sites ℓ A + u) - HB m n ℓ A (sites ℓ A))
    (C₁ * A.card * ((b ^ 23)⁻¹) ^ 3) (((measurable_HB hn hm hℓ A).comp (measurable_const_add _)).sub_const _) fun u hu => by
      have := h1 A u _ hu hω
      rw [← sub_eq_add_neg (sites ℓ A) u]
      linarith
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) h2
  have h3 : b ^ 60 / 2 * (C₁ * A.card * ((b ^ 23)⁻¹) ^ 3) ≤ A.card * (η / 2) := by
    have h4 : C₁ * b⁻¹ ≤ η := by
      have : C₁ / η ≤ b := by linarith
      rw [div_le_iff₀ hη] at this
      rw [← div_eq_mul_inv, div_le_iff₀ hb0]; linarith
    calc _ = C₁ * A.card / 2 * (b ^ 60 * ((b ^ 23)⁻¹) ^ 3) := by ring
      _ ≤ C₁ * A.card / 2 * b⁻¹ := mul_le_mul_of_nonneg_left (pow_omega hb1) (by positivity)
      _ = A.card / 2 * (C₁ * b⁻¹) := by ring
      _ ≤ A.card / 2 * η := by gcongr
      _ = _ := by ring
  linarith

/-- **The lower bound for free crystals.** -/
theorem free_lower {η : ℝ} (hη : 0 < η) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∃ C r ε : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ 0 < ε ∧
    ∀ (A : Finset Site) (c : Plane) (a : ℝ), |a - ℓ| < ε →
    ENNReal.ofReal (Real.exp (-(A.card * (60 * Real.log b + (thL m n ℓ + η))) - C * (bdr ℓ r A).card)) ≤
      ∫⁻ u in {u : A → Plane | ∀ i, u i ∈ Dr ((b ^ 23)⁻¹)}, ENNReal.ofReal (Real.exp (-b ^ 60 *
        (HF m n (fun i : A => c + triPoint a i.1 + u i) - HF m n (fun i : A => c + triPoint a i.1)))) := by
  classical
  obtain ⟨C, r, b₁, hC, hr, hb₁, h⟩ := lower_of_second S hn hm hℓ (half_pos hη)
  obtain ⟨C₁, hC₁, h1⟩ := free_second hn hm hℓ
  refine ⟨b₁ + 16 / ℓ + 4 * C₁ / η, by
    have : 0 ≤ 16 / ℓ + 4 * C₁ / η := by positivity
    linarith, fun b hb => ?_⟩
  have e1 : 0 < 16 / ℓ := by positivity
  have e2 : 0 ≤ 4 * C₁ / η := by positivity
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  set ω := (b ^ 23)⁻¹ with hωd
  have hω0 : 0 < ω := by positivity
  have hω : ω ≤ ℓ / 16 := by
    have h2 : 16 / ℓ ≤ b ^ 23 := by
      have : b ≤ b ^ 23 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc (b ^ 23)⁻¹ ≤ (16 / ℓ)⁻¹ := inv_anti₀ e1 h2
      _ = ℓ / 16 := inv_div _ _
  obtain ⟨W, hW⟩ : ∃ W, W = b ^ 60 * ω ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact mul_pos (pow_pos hb0 60) (pow_pos hω0 2)
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := bdS_le hn hℓ (ε := η / (8 * W * (C₁ + 1))) (by positivity)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_dHV hn hm hℓ).eventually (gt_mem_nhds (show 0 < η / (8 * W) by positivity)))
  refine ⟨C + W / 2 * C₁ * C₂, max r r₂, min ε (ℓ / 2), by positivity, hr.trans (le_max_left _ _), lt_min hε (by positivity),
    fun A c a ha => ?_⟩
  have ha1 : ℓ / 2 ≤ a := by
    have := (abs_lt.mp (ha.trans_le (min_le_right _ _))).1
    linarith
  have ha2 : ∑' z, dHV m n ℓ a z < η / (8 * W) := h3 (by rw [Real.dist_eq]; exact ha.trans_le (min_le_left _ _))
  set d := ∑' z, dHV m n ℓ a z with hd
  have h4 := h b (by linarith) A (fun u => HF m n (fun i : A => c + triPoint a i.1 + u i) - HF m n (fun i : A => c + triPoint a i.1))
    (C₁ * A.card * ω ^ 3 + 2 * ω ^ 2 * A.card * d + C₁ * ω ^ 2 * bdS n ℓ A)
    (((measurable_HF m n).comp (Measurable.of_eval fun i => (measurable_pi_apply i).const_add _)).sub_const _) fun u hu => by
      have h5 := h1 a ha1 A c u _ hu hω
      have h6 : (fun i : A => c + triPoint a i.1 + (-u) i) = fun i : A => c + triPoint a i.1 - u i := by
        funext i; rw [Pi.neg_apply, sub_eq_add_neg]
      rw [h6]
      linarith
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) h4
  have hA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have c1 : (bdr ℓ r A).card ≤ ((bdr ℓ (max r r₂) A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      obtain ⟨h7, p, hp, h8⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h7, p, hp, h8.trans (le_max_left _ _)⟩
  have c2 : (bdr ℓ r₂ A).card ≤ ((bdr ℓ (max r r₂) A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      obtain ⟨h7, p, hp, h8⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h7, p, hp, h8.trans (le_max_right _ _)⟩
  have h5 : b ^ 60 / 2 * (C₁ * A.card * ω ^ 3) ≤ A.card * (η / 8) := by
    have h4 : 4 * C₁ * b⁻¹ ≤ η := by
      have : 4 * C₁ / η ≤ b := by linarith
      rw [div_le_iff₀ hη] at this
      rw [← div_eq_mul_inv, div_le_iff₀ hb0]; linarith
    calc _ = C₁ * A.card / 2 * (b ^ 60 * ((b ^ 23)⁻¹) ^ 3) := by rw [← hωd]; ring
      _ ≤ C₁ * A.card / 2 * b⁻¹ := mul_le_mul_of_nonneg_left (pow_omega hb1) (by positivity)
      _ = A.card / 8 * (4 * C₁ * b⁻¹) := by ring
      _ ≤ A.card / 8 * η := by gcongr
      _ = _ := by ring
  have h6 : b ^ 60 / 2 * (2 * ω ^ 2 * A.card * d) ≤ A.card * (η / 8) := by
    calc _ = A.card * (W * d) := by rw [hW]; ring
      _ ≤ A.card * (W * (η / (8 * W))) := by gcongr
      _ = _ := by field_simp
  have h7 : b ^ 60 / 2 * (C₁ * ω ^ 2 * bdS n ℓ A) ≤ A.card * (η / 8) + W / 2 * C₁ * C₂ * (bdr ℓ (max r r₂) A).card := by
    calc _ = W / 2 * C₁ * bdS n ℓ A := by rw [hW]; ring
      _ ≤ W / 2 * C₁ * (η / (8 * W * (C₁ + 1)) * A.card + C₂ * (bdr ℓ (max r r₂) A).card) := by
          refine mul_le_mul_of_nonneg_left ((h2 A).trans ?_) (by positivity)
          gcongr
      _ = W / 2 * C₁ * (η / (8 * W * (C₁ + 1))) * A.card + W / 2 * C₁ * C₂ * (bdr ℓ (max r r₂) A).card := by ring
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hA
          have : W / 2 * C₁ * (η / (8 * W * (C₁ + 1))) = η / 16 * (C₁ / (C₁ + 1)) := by field_simp; ring
          rw [this]
          have h8 : C₁ / (C₁ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          nlinarith
  have h8 := mul_le_mul_of_nonneg_left c1 hC
  have h9 : 0 ≤ A.card * η := mul_nonneg hA hη.le
  linarith

end

end LJ.Low