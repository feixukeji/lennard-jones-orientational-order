import LJLow.Fit

/-!
# The partition function of a square

The grand canonical partition function of one square with side `b²` at inverse temperature `b⁶⁰`, for the
part of the energy which is attached to the square, is at most `exp (b⁴ (ρ λ₊ + η))` for large `b`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ
open LJ.Local (lat lat_sub)

/-! ### Sums over the number of points -/

lemma tsum_inv_fact : ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ = ENNReal.ofReal (Real.exp 1) := by
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹) (Real.exp 1) := by
    have := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at this
    simpa using this
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h1.summable]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- The integral over labelled configurations is determined by the injective ones. -/
lemma cT_le_inj {κ : Type} [Fintype κ] {D : Set Plane} (hD : MeasurableSet D) {F : Finset Plane → ℝ≥0∞}
    {g : (κ → Plane) → ℝ≥0∞} (h : ∀ x : κ → Plane, Function.Injective x → (∀ i, x i ∈ D) → F (im x) ≤ g x) :
    cT κ D F ≤ ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ D}, g x := by
  unfold cT
  refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_pi hD)).mpr ?_)
  have h1 : ∀ᵐ x : κ → Plane, Function.Injective x := by
    rw [ae_iff]; exact volume_not_injective
  filter_upwards [h1] with x hx hxD using h x hx hxD

/-- Integration of a pointwise bound with three terms. -/
lemma cI_three {D : Set Plane} (hD : MeasurableSet D) {F : Finset Plane → ℝ≥0∞} {t₁ t₂ : ℕ → ℝ≥0∞} {ι : Type}
    (N : Finset ι) (σ : ι → ℕ → Type) [∀ i k, Fintype (σ i k)] (t : ∀ i k, σ i k → (Fin k → Plane) → ℝ≥0∞)
    (ht : ∀ i k s, Measurable (t i k s))
    (h : ∀ (k : ℕ) (x : Fin k → Plane), Function.Injective x → (∀ i, x i ∈ D) →
      F (im x) ≤ t₁ k + t₂ k + ∑ i ∈ N, ∑ s, t i k s x) :
    cI D F ≤ ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * (t₁ k * volume D ^ k) +
      ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * (t₂ k * volume D ^ k) +
      ∑ i ∈ N, ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * ∑ s, ∫⁻ x in {x : Fin k → Plane | ∀ i, x i ∈ D}, t i k s x := by
  have hint : ∀ k : ℕ, cT (Fin k) D F ≤ t₁ k * volume D ^ k + t₂ k * volume D ^ k +
      ∑ i ∈ N, ∑ s, ∫⁻ x in {x : Fin k → Plane | ∀ i, x i ∈ D}, t i k s x := fun k => by
    refine (cT_le_inj hD (h k)).trans (le_of_eq ?_)
    rw [lintegral_add_left measurable_const, setLIntegral_const, volume_pi_const, Fintype.card_fin,
      lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun s _ => ht i k s, add_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun s _ => ht i k s
  unfold cI
  refine (ENNReal.tsum_le_tsum fun k => mul_le_mul_right (hint k) _).trans (le_of_eq ?_)
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  congr 1
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact tsum_congr fun k => Finset.mul_sum _ _ _

/-- The sum over the configurations which fit a frame. -/
lemma frame_sum {κ : Type} [Fintype κ] {D : Set Plane} (hD : MeasurableSet D) {V : ℝ} (hV : 0 ≤ V)
    (hvol : volume D = ENNReal.ofReal V) {H : (κ → Plane) → ℝ≥0∞} (hH : Measurable H) (hHt : ∀ η, H η ≠ ⊤)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (c : κ → Plane) {ζ : ℝ} (hζ : 0 ≤ ζ) (hy : 1 ≤ ζ * V) (k₀ : ℕ) :
    ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * ∑ σ : κ ↪ Fin k, ∫⁻ x in {x : Fin k → Plane | ∀ i, x i ∈ D},
      (if k ≤ Fintype.card κ + k₀ then ENNReal.ofReal (ζ ^ k) else 0) * H (fun v => O.symm (x (σ v) - c v)) ≤
      ((k₀ + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (ζ ^ Fintype.card κ * (ζ * V) ^ k₀) * ∫⁻ η, H η) := by
  set a := Fintype.card κ with ha
  set I := ∫⁻ η, H η with hI
  set B := ENNReal.ofReal (ζ ^ a * (ζ * V) ^ k₀) * I with hB
  have hterm : ∀ k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * ∑ σ : κ ↪ Fin k, ∫⁻ x in {x : Fin k → Plane | ∀ i, x i ∈ D},
      (if k ≤ a + k₀ then ENNReal.ofReal (ζ ^ k) else 0) * H (fun v => O.symm (x (σ v) - c v)) ≤
      if k ∈ Finset.Icc a (a + k₀) then B else 0 := fun k => by
    by_cases hk1 : k < a
    · have : IsEmpty (κ ↪ Fin k) := Function.Embedding.isEmpty_of_card_lt (by rwa [Fintype.card_fin])
      rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      exact zero_le
    by_cases hk2 : k ≤ a + k₀
    swap
    · simp_rw [ite_eq_right hk2, zero_mul, lintegral_zero]
      rw [Finset.sum_const_zero, mul_zero]
      exact zero_le
    push Not at hk1
    rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)]
    simp_rw [ite_eq_left hk2]
    have h1 : ∀ σ : κ ↪ Fin k, ∫⁻ x in {x : Fin k → Plane | ∀ i, x i ∈ D},
        ENNReal.ofReal (ζ ^ k) * H (fun v => O.symm (x (σ v) - c v)) ≤
          ENNReal.ofReal (ζ ^ k) * (I * ENNReal.ofReal V ^ (k - a)) := fun σ => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ?_ _
      have h2 := lint_sub σ hD (by rw [hvol]; exact ENNReal.ofReal_ne_top)
        (H := fun y => H fun v => O.symm (y v - c v)) fun y => hHt _
      rwa [lint_frame O c hH, Fintype.card_fin, hvol] at h2
    refine (mul_le_mul_right (Finset.sum_le_sum fun σ _ => h1 σ) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, ← ha,
      ← mul_assoc]
    have h3 : ((k.factorial : ℝ≥0∞))⁻¹ * (k.descFactorial a : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.div_eq_inv_mul]
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul]
      have h4 := Nat.factorial_mul_descFactorial hk1
      have h5 : k.descFactorial a ≤ k.factorial := by
        rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      exact_mod_cast h5
    refine (mul_le_mul_left h3 _).trans ?_
    rw [one_mul, hB, ← ENNReal.ofReal_pow hV, mul_comm I, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_right₀ hy (by omega)
  refine (ENNReal.tsum_le_tsum hterm).trans (le_of_eq ?_)
  rw [tsum_eq_sum (s := Finset.Icc a (a + k₀)) fun k hk => ite_eq_right hk,
    Finset.sum_congr rfl fun k hk => ite_eq_left hk, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  congr 2; omega

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The three classes of configurations. -/
theorem block_fixed (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {G : Ker} {J c₀ b : ℝ} (hc₀ : 0 < c₀) (hb : 2 ≤ b) (q : Plane)
    {N : Finset (Plane × Plane)} {ζ B₁ : ℝ} (hζ : 0 ≤ ζ) (hy : 1 ≤ ζ * b ^ 4) {bd : ℕ → ℝ} (hbd0 : ∀ k, 0 ≤ bd k)
    (hgood : ∀ (k : ℕ) (x : Fin k → Plane), Function.Injective x → (∀ i, x i ∈ Sq q (b ^ 2)) → S.Good b q (im x) →
      k ≤ kB ℓ b ∨ ∃ τ ∈ N, k ≤ (fA ℓ q b τ.1 τ.2).card + kB ℓ b ∧ ∃ σ : ↥(fA ℓ q b τ.1 τ.2) ↪ Fin k,
        ENNReal.ofReal (Real.exp (-S.Fq G c₀ b q (im x))) ≤ ENNReal.ofReal (Real.exp 1) *
          S.Hf G J b q τ.1 (isoOf ℓ τ.2) (Subtype.val : ↥(fA ℓ q b τ.1 τ.2) → Site)
            (fun v => (isoOf ℓ τ.2).symm (x (σ v) - (τ.1 + isoOf ℓ τ.2 (triPoint ℓ v.1)))))
    (hbad : ∀ X : Finset Plane, (X : Set Plane) ⊆ Sq q (b ^ 2) → ¬ S.Good b q X →
      Real.exp (-S.Fq G c₀ b q X) ≤ bd X.card)
    (hbd : ∀ k, (ζ * b ^ 4) ^ k * bd k ≤ B₁) :
    cI (Sq q (b ^ 2)) (fun X => ENNReal.ofReal (ζ ^ X.card) * ENNReal.ofReal (Real.exp (-S.Fq G c₀ b q X))) ≤
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal B₁ +
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal ((ζ * b ^ 4) ^ kB ℓ b) +
      ∑ τ ∈ N, ((kB ℓ b + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (ζ ^ (fA ℓ q b τ.1 τ.2).card * (ζ * b ^ 4) ^ kB ℓ b) *
        ∫⁻ η, ENNReal.ofReal (Real.exp 1) *
          S.Hf G J b q τ.1 (isoOf ℓ τ.2) (Subtype.val : ↥(fA ℓ q b τ.1 τ.2) → Site) η) := by
  classical
  set D := Sq q (b ^ 2) with hD
  have hDm : MeasurableSet D := measurableSet_Sq q _
  have hvol : volume D = ENNReal.ofReal (b ^ 4) := by
    rw [hD, volume_Sq _ (by positivity)]; congr 1; ring
  set k₀ := kB ℓ b with hk₀
  set H : (τ : Plane × Plane) → (↥(fA ℓ q b τ.1 τ.2) → Plane) → ℝ≥0∞ := fun τ η => ENNReal.ofReal (Real.exp 1) *
    S.Hf G J b q τ.1 (isoOf ℓ τ.2) (Subtype.val : ↥(fA ℓ q b τ.1 τ.2) → Site) η with hH
  have hHm : ∀ τ, Measurable (H τ) := fun τ => (S.measurable_Hf G J b q τ.1 (isoOf ℓ τ.2) _).const_mul _
  have hHt : ∀ τ η, H τ η ≠ ⊤ := fun τ η => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (S.Hf_ne_top G J b q τ.1 _ _ η)
  -- the terms
  set t₁ : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (ζ ^ k * bd k) with ht₁
  set t₂ : ℕ → ℝ≥0∞ := fun k => if k ≤ k₀ then ENNReal.ofReal (ζ ^ k) else 0 with ht₂
  set t₃ : (τ : Plane × Plane) → (k : ℕ) → (↥(fA ℓ q b τ.1 τ.2) ↪ Fin k) → (Fin k → Plane) → ℝ≥0∞ := fun τ k σ x =>
    (if k ≤ Fintype.card ↥(fA ℓ q b τ.1 τ.2) + k₀ then ENNReal.ofReal (ζ ^ k) else 0) *
      H τ (fun v => (isoOf ℓ τ.2).symm (x (σ v) - (τ.1 + isoOf ℓ τ.2 (triPoint ℓ v.1)))) with ht₃
  have ht₃m : ∀ τ k σ, Measurable (t₃ τ k σ) := fun τ k σ => by
    refine ((hHm τ).comp ?_).const_mul _
    exact measurable_pi_iff.mpr fun v => (isoOf ℓ τ.2).symm.continuous.measurable.comp
      ((measurable_pi_apply _).sub_const _)
  have hpt : ∀ (k : ℕ) (x : Fin k → Plane), Function.Injective x → (∀ i, x i ∈ D) →
      ENNReal.ofReal (ζ ^ (im x).card) * ENNReal.ofReal (Real.exp (-S.Fq G c₀ b q (im x))) ≤
        t₁ k + t₂ k + ∑ τ ∈ N, ∑ σ, t₃ τ k σ x := fun k x hx hxD => by
    have hc : (im x).card = k := by rw [card_im hx, Fintype.card_fin]
    have hsub : (im x : Set Plane) ⊆ D := fun y hy => by
      obtain ⟨i, rfl⟩ := mem_im.mp (Finset.mem_coe.mp hy); exact hxD i
    rw [hc]
    by_cases hg : S.Good b q (im x)
    · rcases hgood k x hx hxD hg with h | ⟨τ, hτ, hk, σ, h⟩
      · refine le_trans ?_ (le_trans le_add_self le_self_add)
        rw [ht₂]; dsimp only; rw [ite_eq_left h]
        refine mul_le_of_le_one_right' ?_
        rw [ENNReal.ofReal_le_one]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (S.Fq_nonneg hc₀ hb G q _))
      · refine le_trans ?_ le_add_self
        refine le_trans ?_ (Finset.single_le_sum (f := fun τ => ∑ σ, t₃ τ k σ x) (fun _ _ => zero_le) hτ)
        refine le_trans ?_ (Finset.single_le_sum (f := fun σ => t₃ τ k σ x) (fun _ _ => zero_le) (Finset.mem_univ σ))
        rw [ht₃]; dsimp only
        rw [ite_eq_left (by rw [Fintype.card_coe]; exact hk)]
        exact mul_le_mul_right h _
    · refine le_trans ?_ (le_trans le_self_add le_self_add)
      rw [ht₁]; dsimp only
      rw [ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      have := hbad _ hsub hg
      rwa [hc] at this
  -- integration
  have h3 := cI_three hDm (F := fun X => ENNReal.ofReal (ζ ^ X.card) * ENNReal.ofReal (Real.exp (-S.Fq G c₀ b q X)))
    (t₁ := t₁) (t₂ := t₂) N (fun τ k => ↥(fA ℓ q b τ.1 τ.2) ↪ Fin k) t₃ ht₃m hpt
  refine h3.trans ?_
  clear h3 hpt
  have hpw : ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal (ζ ^ k * r) * volume D ^ k =
      ENNReal.ofReal ((ζ * b ^ 4) ^ k * r) := fun k r hr => by
    rw [hvol, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← tsum_inv_fact, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
    rw [ht₁]; dsimp only
    rw [hpw k _ (hbd0 k)]
    exact ENNReal.ofReal_le_ofReal (hbd k)
  · rw [← tsum_inv_fact, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
    rw [ht₂]; dsimp only
    split_ifs with h
    · have := hpw k 1 zero_le_one
      rw [mul_one, mul_one] at this
      rw [this]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hy h)
    · rw [zero_mul]; exact zero_le
  · refine Finset.sum_le_sum fun τ _ => ?_
    have h := frame_sum hDm (by positivity : 0 ≤ b ^ 4) hvol (hHm τ) (hHt τ) (isoOf ℓ τ.2)
      (fun v => τ.1 + isoOf ℓ τ.2 (triPoint ℓ v.1)) hζ hy k₀
    have hcc : Fintype.card ↥(fA ℓ q b τ.1 τ.2) = (fA ℓ q b τ.1 τ.2).card := Fintype.card_coe _
    rw [← hcc]
    exact h
end SPair

end LJ.Low