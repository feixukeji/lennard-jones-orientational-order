import LJLow.Block

/-!
# The bound for the partition function of a square
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ
open LJ.Local (lat lat_sub)
open SPair (kB card_le_kB)

/-- The density of the triangular lattice with spacing `ℓ`. -/
noncomputable def rhoL (ℓ : ℝ) : ℝ := 2 / (Real.sqrt 3 * ℓ ^ 2)

/-- The harmonic constant `ϑ_ℓ = -log (2π) + ½ ∫ log det D`. -/
noncomputable def thL (m n ℓ : ℝ) : ℝ := -Real.log (2 * Real.pi) + ldD m n ℓ / 2

lemma rhoL_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < rhoL ℓ := by unfold rhoL; positivity

/-- The numbers of sites of a frame. -/
lemma frame_count {ℓ : ℝ} (hℓ : 0 < ℓ) {b : ℝ} (hb : 1 ≤ b) (hbℓ : 20 + ℓ ≤ b) {q p g : Plane}
    (hp : p ∈ Sq q (b ^ 2)) (hg : ‖g‖ = ℓ) (s : ↥(fA ℓ q b p g) → Prop) [DecidablePred s]
    (hs : ∀ v, s v ↔ p + lat g v.1 ∈ Sqi q (b ^ 2) (10 * b)) :
    (fA ℓ q b p g).card ≤ Fintype.card {v // s v} + kB ℓ b ∧ (Fintype.card {v // s v} : ℝ) ≤ rhoL ℓ * b ^ 4 := by
  classical
  have hb0 : 0 < b := by linarith
  constructor
  · set T : Finset Plane := Finset.univ.image fun v : {v // ¬ s v} => p + lat g v.1.1 with hT
    have hinj : Function.Injective fun v : {v // ¬ s v} => p + lat g v.1.1 := fun v w h => by
      by_contra hne
      have h1 := lat_far hℓ hg (v := v.1.1) (w := w.1.1) fun h' => hne (Subtype.ext (Subtype.ext h'))
      rw [add_left_cancel h, sub_self, norm_zero] at h1
      linarith
    have h1 : T.card ≤ kB ℓ b := by
      refine card_le_kB hℓ hb hbℓ (r := 10 * b) (by positivity) le_rfl (q := q) (fun y hy => ?_) fun y hy y' hy' hne => ?_
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨Sqi_subset (by positivity) ((mem_fA hℓ hb0 hp hg).mp v.1.2), fun h => v.2 ((hs _).mpr h)⟩
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hy'
        have h1 := lat_far hℓ hg (v := v.1.1) (w := w.1.1) fun h' => hne (by rw [h'])
        rw [add_sub_add_left_eq_sub]; linarith
    rw [hT, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe] at h1
    omega
  · have hinj : Function.Injective fun v : {v // s v} => v.1.1 := fun v w h => Subtype.ext (Subtype.ext h)
    have h1 := card_sites_le (A := Finset.univ.image fun v : {v // s v} => v.1.1) hℓ (M := b ^ 2) (r := 10 * b) (q := q)
      (p := p) (by linarith) (by positivity) hg fun v hv => by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
        exact (hs w.1).mp w.2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
    unfold rhoL
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- The factor for high energies. -/
lemma bad_factor {y κ B : ℝ} {K : ℕ} (hK : 0 < K) (hy : 1 ≤ y) (hκ : 0 ≤ κ) (hyκ : y ≤ Real.exp κ) (k : ℕ) :
    y ^ k * Real.exp (-(B + κ * max 0 ((k : ℝ) ^ 2 / K - k))) ≤ y ^ (2 * K) * Real.exp (-B) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hy0 : 0 < y := by linarith
  rcases le_or_gt k (2 * K) with h | h
  · refine mul_le_mul (pow_le_pow_right₀ hy h) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    have := mul_nonneg hκ (le_max_left 0 ((k : ℝ) ^ 2 / K - k))
    linarith
  · have h1 : (k : ℝ) ≤ max 0 ((k : ℝ) ^ 2 / K - k) := by
      refine le_trans ?_ (le_max_right _ _)
      have h2 : (2 : ℝ) * K ≤ k := by exact_mod_cast h.le
      have h3 : 2 * (k : ℝ) ≤ (k : ℝ) ^ 2 / K := by
        rw [le_div_iff₀ hK0, pow_two]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
    have h2 : Real.exp (-(B + κ * max 0 ((k : ℝ) ^ 2 / K - k))) ≤ Real.exp (-B) * (Real.exp κ ^ k)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h1 hκ
      linarith
    calc _ ≤ y ^ k * (Real.exp (-B) * (Real.exp κ ^ k)⁻¹) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (-B) * (y ^ k * (Real.exp κ ^ k)⁻¹) := by ring
      _ ≤ Real.exp (-B) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hy0.le hyκ k
      _ ≤ y ^ (2 * K) * Real.exp (-B) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (one_le_pow₀ hy) (Real.exp_pos _).le

/-- Collection of the errors. -/
lemma collect {b η C₀ C₁ δ R : ℝ} (hb : 97 ≤ b) (hη : 0 < η) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hR : 0 ≤ R)
    (hΛ : Real.log b ≤ δ * b) (hδ1 : 130 * C₁ * δ ≤ 1 / 16) (hδ2 : (104 + 126 * C₀) * δ ≤ η / 8) (hδ0 : 0 ≤ δ)
    (hb1 : 8 * (C₀ + 1) / η ≤ b) (hb2 : 4 / η ≤ b) {y ζ N : ℝ} {k₀ K : ℕ} (hk₀ : (k₀ : ℝ) ≤ C₀ * b ^ 3)
    (hK : (K : ℝ) ≤ C₁ * b ^ 4) (hy0 : 0 < y) (hy : y ≤ b ^ 65) (hζ0 : 0 < ζ) (hζ : ζ ≤ b ^ 61)
    (hN0 : 0 ≤ N) (hN : N ≤ b ^ 104) :
    Real.exp 1 * (y ^ (2 * K) * Real.exp (-(b ^ 5 / 8))) + Real.exp 1 * y ^ k₀ +
      N * ((k₀ + 1) * (ζ ^ k₀ * y ^ k₀ * (Real.exp 1 * Real.exp (R + b ^ 4 * (η / 8))))) ≤
      Real.exp (R + b ^ 4 * η) := by
  have hb0 : 0 < b := by linarith
  have h1b : 1 ≤ b := by linarith
  set Λ := Real.log b with hΛd
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg h1b
  have hbe : ∀ j : ℕ, b ^ j = Real.exp (j * Λ) := fun j => by
    rw [Real.exp_nat_mul, hΛd, Real.exp_log hb0]
  have hye : ∀ j : ℕ, y ^ j ≤ Real.exp (65 * j * Λ) := fun j => by
    calc y ^ j ≤ (b ^ 65) ^ j := pow_le_pow_left₀ hy0.le hy j
      _ = _ := by rw [← pow_mul, hbe]; push_cast; rfl
  have hζe : ∀ j : ℕ, ζ ^ j ≤ Real.exp (61 * j * Λ) := fun j => by
    calc ζ ^ j ≤ (b ^ 61) ^ j := pow_le_pow_left₀ hζ0.le hζ j
      _ = _ := by rw [← pow_mul, hbe]; push_cast; rfl
  have b4 : b ≤ b ^ 4 := le_self_pow₀ h1b (by norm_num)
  have hηb : 4 ≤ η * b := by rwa [div_le_iff₀' hη] at hb2
  have hηb' : 8 * (C₀ + 1) ≤ η * b := by rwa [div_le_iff₀' hη] at hb1
  have hb3 : 1 ≤ b ^ 3 := one_le_pow₀ h1b
  -- the exponents
  have hk₀Λ : k₀ * Λ ≤ C₀ * δ * b ^ 4 := by
    calc k₀ * Λ ≤ C₀ * b ^ 3 * (δ * b) := by gcongr
      _ = _ := by ring
  have hk₀1 : (k₀ : ℝ) + 1 ≤ η / 8 * b ^ 4 := by
    calc (k₀ : ℝ) + 1 ≤ (C₀ + 1) * b ^ 3 := by nlinarith
      _ ≤ η * b / 8 * b ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have hδb : 104 * Λ + 126 * (k₀ * Λ) ≤ η / 8 * b ^ 4 := by
    have e1 : 104 * Λ ≤ 104 * δ * b ^ 4 := by
      calc 104 * Λ ≤ 104 * (δ * b) := by linarith
        _ = 104 * δ * b := by ring
        _ ≤ _ := by gcongr
    have e2 := mul_le_mul_of_nonneg_right hδ2 (by positivity : 0 ≤ b ^ 4)
    nlinarith
  have hexp2 : (3 : ℝ) ≤ Real.exp (b ^ 4 * (η / 2)) := by
    have e1 : 2 ≤ b ^ 4 * (η / 2) := by nlinarith
    linarith [Real.add_one_le_exp (b ^ 4 * (η / 2))]
  set E := Real.exp (R + b ^ 4 * (η / 2)) with hE
  have hE1 : 1 ≤ E := by rw [hE, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  -- first term
  have t1 : Real.exp 1 * (y ^ (2 * K) * Real.exp (-(b ^ 5 / 8))) ≤ E := by
    refine le_trans ?_ hE1
    calc _ ≤ Real.exp 1 * (Real.exp (65 * (2 * K : ℕ) * Λ) * Real.exp (-(b ^ 5 / 8))) := by gcongr; exact hye _
      _ = Real.exp (1 + 130 * (K * Λ) - b ^ 5 / 8) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have e1 : (K : ℝ) * Λ ≤ C₁ * δ * b ^ 5 := by
            calc (K : ℝ) * Λ ≤ C₁ * b ^ 4 * (δ * b) := by gcongr
              _ = _ := by ring
          have e2 := mul_le_mul_of_nonneg_right hδ1 (by positivity : 0 ≤ b ^ 5)
          have e3 : b ≤ b ^ 5 := le_self_pow₀ h1b (by norm_num)
          nlinarith
  have t2 : Real.exp 1 * y ^ k₀ ≤ E := by
    calc _ ≤ Real.exp 1 * Real.exp (65 * k₀ * Λ) := by gcongr; exact hye _
      _ = Real.exp (1 + 65 * (k₀ * Λ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ E := by
          refine Real.exp_le_exp.mpr ?_
          have e1 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
          have e2 : 0 ≤ k₀ * Λ := by positivity
          nlinarith [(by positivity : 0 ≤ b ^ 4 * η)]
  have t3 : N * ((k₀ + 1) * (ζ ^ k₀ * y ^ k₀ * (Real.exp 1 * Real.exp (R + b ^ 4 * (η / 8))))) ≤ E := by
    calc _ ≤ Real.exp (104 * Λ) * (Real.exp k₀ * (Real.exp (61 * k₀ * Λ) * Real.exp (65 * k₀ * Λ) *
          (Real.exp 1 * Real.exp (R + b ^ 4 * (η / 8))))) := by
          have e1 : N ≤ Real.exp (104 * Λ) := hN.trans (le_of_eq (by rw [hbe]; norm_num))
          have e2 : (k₀ : ℝ) + 1 ≤ Real.exp k₀ := Real.add_one_le_exp _
          have e3 := hζe k₀
          have e4 := hye k₀
          gcongr
      _ = Real.exp (104 * Λ + 126 * (k₀ * Λ) + (k₀ + 1) + (R + b ^ 4 * (η / 8))) := by
          simp only [← Real.exp_add]; congr 1; ring
      _ ≤ E := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [(by positivity : 0 ≤ b ^ 4 * η)]
  calc _ ≤ 3 * E := by linarith
    _ ≤ Real.exp (b ^ 4 * (η / 2)) * E := by gcongr
    _ = _ := by rw [hE, ← Real.exp_add]; congr 1; ring

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The term of one frame. -/
lemma frame_term (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {G : Ker} {J b μ : ℝ} (hb1 : 1 ≤ b) (hbℓ : 20 + ℓ ≤ b)
    {q : Plane} {τ : Plane × Plane} (hp : τ.1 ∈ Sq q (b ^ 2)) (hg : ‖τ.2‖ = ℓ) {y : ℝ}
    (hζl : 1 ≤ b ^ 60 * Real.exp (thL m n ℓ + μ)) (hy : 0 ≤ y)
    (hint : ∀ (q p g : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane), ‖g‖ = ℓ →
      (∀ v, lat g v = O (triPoint ℓ v)) → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {z : κ → Site},
      Function.Injective z → ∀ (s : κ → Prop) [DecidablePred s],
      (∀ v, s v → p + lat g (z v) ∈ Sqi q (b ^ 2) (10 * b)) →
      (∀ u, p + lat g u ∈ Sqi q (b ^ 2) (7 * b) → ∃ v, z v = u) →
      ∫⁻ η in {η : κ → Plane | ∀ v, η v ∈ Metric.closedBall (0 : Plane) (2 * (b ^ 23)⁻¹)},
        ENNReal.ofReal (Real.exp (-((b ^ 60 - 3 * b ^ 30) / 2) *
          (co η ⬝ᵥ S.TM G J z (dom q p O b) *ᵥ co η))) ≤
        ENNReal.ofReal ((2 * Real.pi / b ^ 60 * Real.exp (η / (8 * rhoL ℓ) / 2 -
          (ldD m n ℓ - η / (8 * rhoL ℓ)) / 2)) ^ Fintype.card {v // s v})) :
    ((kB ℓ b + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((b ^ 60 * Real.exp (thL m n ℓ + μ)) ^ (fA ℓ q b τ.1 τ.2).card *
      y ^ kB ℓ b) * ∫⁻ η, ENNReal.ofReal (Real.exp 1) *
        S.Hf G J b q τ.1 (isoOf ℓ τ.2) (Subtype.val : ↥(fA ℓ q b τ.1 τ.2) → Site) η) ≤
      ENNReal.ofReal ((kB ℓ b + 1) * ((b ^ 60 * Real.exp (thL m n ℓ + μ)) ^ kB ℓ b * y ^ kB ℓ b * (Real.exp 1 *
        Real.exp (b ^ 4 * (rhoL ℓ * max μ 0) + b ^ 4 * (η / 8))))) := by
  classical
  have hρ := rhoL_pos hℓ
  have hb0 : 0 < b := by linarith
  set s : ↥(fA ℓ q b τ.1 τ.2) → Prop := fun v => τ.1 + lat τ.2 v.1 ∈ Sqi q (b ^ 2) (10 * b) with hs
  obtain ⟨c1, c2⟩ := frame_count hℓ hb1 hbℓ hp hg s fun v => Iff.rfl
  have h4 := hint q τ.1 τ.2 (isoOf ℓ τ.2) hg (isoOf_spec hℓ hg)
    (z := (Subtype.val : ↥(fA ℓ q b τ.1 τ.2) → Site)) Subtype.val_injective s (fun v hv => hv)
    fun u hu => ⟨⟨u, (mem_fA hℓ hb0 hp hg).mpr hu⟩, rfl⟩
  have hpi := Real.pi_pos
  generalize Fintype.card {v // s v} = a₀ at c1 c2 h4
  set P := 2 * Real.pi / b ^ 60 * Real.exp (η / (8 * rhoL ℓ) / 2 - (ldD m n ℓ - η / (8 * rhoL ℓ)) / 2) with hP
  have hP0 : 0 < P := by positivity
  have h5 : ∫⁻ η, ENNReal.ofReal (Real.exp 1) *
      S.Hf G J b q τ.1 (isoOf ℓ τ.2) (Subtype.val : ↥(fA ℓ q b τ.1 τ.2) → Site) η ≤ ENNReal.ofReal (Real.exp 1) *
        ENNReal.ofReal (P ^ a₀) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    unfold Hf
    rw [lintegral_indicator (measurableSet_pi Metric.isClosed_closedBall.measurableSet)]
    exact h4
  refine (mul_le_mul_right (mul_le_mul_right h5 _) _).trans ?_
  have hζ0 : 0 < b ^ 60 * Real.exp (thL m n ℓ + μ) := by positivity
  have e1 : b ^ 60 * Real.exp (thL m n ℓ + μ) * P = Real.exp (μ + η / (8 * rhoL ℓ)) := by
    have e2 : Real.exp (thL m n ℓ + μ) * Real.exp (η / (8 * rhoL ℓ) / 2 - (ldD m n ℓ - η / (8 * rhoL ℓ)) / 2) *
        Real.exp (Real.log (2 * Real.pi)) = Real.exp (μ + η / (8 * rhoL ℓ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; unfold thL; ring
    rw [Real.exp_log (by positivity)] at e2
    rw [← e2, hP]; field_simp
  generalize b ^ 60 * Real.exp (thL m n ℓ + μ) = ζ at e1 hζl hζ0
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hε0 : 0 < η / (8 * rhoL ℓ) := by positivity
  have e5 : rhoL ℓ * (η / (8 * rhoL ℓ)) = η / 8 := by field_simp
  generalize η / (8 * rhoL ℓ) = ε at e1 hε0 e5
  have e3 : (a₀ : ℝ) * (μ + ε) ≤ a₀ * (max μ 0 + ε) :=
    mul_le_mul_of_nonneg_left (by linarith [le_max_left μ 0]) (Nat.cast_nonneg _)
  have e4 : (a₀ : ℝ) * (max μ 0 + ε) ≤ rhoL ℓ * b ^ 4 * (max μ 0 + ε) :=
    mul_le_mul_of_nonneg_right c2 (add_nonneg (le_max_right _ _) hε0.le)
  have e6 : (a₀ : ℝ) * (μ + ε) ≤ b ^ 4 * (rhoL ℓ * max μ 0) + b ^ 4 * (η / 8) := by
    calc (a₀ : ℝ) * (μ + ε) ≤ rhoL ℓ * b ^ 4 * (max μ 0 + ε) := e3.trans e4
      _ = b ^ 4 * (rhoL ℓ * max μ 0) + b ^ 4 * (rhoL ℓ * ε) := by ring
      _ = _ := by rw [e5]
  have hPa : 0 ≤ Real.exp 1 * P ^ a₀ := by positivity
  have hyk : 0 ≤ y ^ kB ℓ b := by positivity
  calc ζ ^ (fA ℓ q b τ.1 τ.2).card * y ^ kB ℓ b * (Real.exp 1 * P ^ a₀) ≤
        ζ ^ (a₀ + kB ℓ b) * y ^ kB ℓ b * (Real.exp 1 * P ^ a₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hζl c1) hyk) hPa
    _ = ζ ^ kB ℓ b * y ^ kB ℓ b * (Real.exp 1 * (ζ * P) ^ a₀) := by rw [pow_add, mul_pow ζ]; ring
    _ ≤ _ := by
          rw [e1, ← Real.exp_nat_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e6) (Real.exp_pos _).le)
            (by positivity)

/-- **The partition function of a square.** -/
theorem block (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {c₀ η K₀ : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    ∃ G : Ker, G.Rapid ∧ (∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) ∧ G.k 0 = 0 ∧ ∃ b₁ : ℝ, 2 ≤ b₁ ∧ ∀ b, b₁ ≤ b →
      ∀ μ : ℝ, |μ| ≤ K₀ → ∀ q : Plane,
        cI (Sq q (b ^ 2)) (fun X => ENNReal.ofReal ((b ^ 60 * Real.exp (thL m n ℓ + μ)) ^ X.card) *
          ENNReal.ofReal (Real.exp (-S.Fq G c₀ b q X))) ≤
          ENNReal.ofReal (Real.exp (b ^ 4 * (rhoL ℓ * max μ 0 + η))) := by
  classical
  obtain ⟨c, hc, harm⟩ := S.exists_harm hn hm hℓ
  have hρ := rhoL_pos hℓ
  set ε := η / (8 * rhoL ℓ) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨G, J, -, hG, hG0, hr, hJ, h1, h2⟩ := harm ε hε0
  obtain ⟨b₂, hb₂, hgood⟩ := S.good_bound hn hm hℓ hc₀ hr hG hG0 J
  obtain ⟨b₃, hb₃, hint⟩ := S.frame_int hn hm hℓ hr hc (half_pos hε0) h1 h2
  obtain ⟨κ₀, hκ₀, hbad⟩ := S.Fq_bad hℓ hc₀
  refine ⟨G, hr, hG, hG0, ?_⟩
  set C₀ := 8 * (20 + 3 / 2 * ℓ) / ℓ ^ 2 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set C₁ := (2 / ℓ + 1) ^ 2 + 1 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set A := |thL m n ℓ| + |K₀| with hA
  have hA0 : 0 ≤ A := by positivity
  set δ := min (1 / (2080 * C₁)) (min (η / (8 * (104 + 126 * C₀))) (κ₀ / 65)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hlog : ∀ᶠ b : ℝ in atTop, Real.log b ≤ δ * b := by
    have := Real.isLittleO_log_id_atTop.bound hδ0
    filter_upwards [this, eventually_ge_atTop 1] with b hb hb1
    rw [Real.norm_of_nonneg (Real.log_nonneg hb1), id, Real.norm_of_nonneg (by linarith)] at hb
    exact hb
  obtain ⟨b₄, hb₄⟩ := eventually_atTop.mp hlog
  set b₅ := 97 + |b₂| + |b₃| + |b₄| + c₀⁻¹ + Real.exp A + 8 * (C₀ + 1) / η + 4 / η + (20 + ℓ) with hb₅
  have hb₅' : 0 ≤ |b₂| ∧ 0 ≤ |b₃| ∧ 0 ≤ |b₄| ∧ 0 ≤ c₀⁻¹ ∧ 0 ≤ Real.exp A ∧ 0 ≤ 8 * (C₀ + 1) / η ∧ 0 ≤ 4 / η :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, by positivity, (Real.exp_pos _).le, by positivity, by positivity⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hb₅'
  refine ⟨b₅, by rw [hb₅]; linarith, fun b hb μ hμ q => ?_⟩
  have b97 : 97 ≤ b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hbb₂ : b₂ ≤ b := by linarith [le_abs_self b₂]
  have hbb₃ : b₃ ≤ b := by linarith [le_abs_self b₃]
  have hbb₄ : b₄ ≤ b := by linarith [le_abs_self b₄]
  have hbA : Real.exp A ≤ b := by linarith
  have hbℓ : 20 + ℓ ≤ b := by linarith
  have hΛ := hb₄ b hbb₄
  -- the activity
  set ζ := b ^ 60 * Real.exp (thL m n ℓ + μ) with hζ
  have hζ0 : 0 < ζ := by positivity
  have habs : |thL m n ℓ + μ| ≤ A := (abs_add_le _ _).trans (by rw [hA]; linarith [hμ, le_abs_self K₀])
  have hζu : ζ ≤ b ^ 61 := by
    calc ζ ≤ b ^ 60 * b := by
          rw [hζ]; gcongr
          exact (Real.exp_le_exp.mpr ((le_abs_self _).trans habs)).trans hbA
      _ = _ := by ring
  have hζl : 1 ≤ ζ := by
    have e1 : b⁻¹ ≤ Real.exp (thL m n ℓ + μ) := by
      calc b⁻¹ ≤ (Real.exp A)⁻¹ := inv_anti₀ (Real.exp_pos _) hbA
        _ = Real.exp (-A) := (Real.exp_neg _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1])
    calc (1 : ℝ) ≤ b ^ 59 := one_le_pow₀ hb1
      _ = b ^ 60 * b⁻¹ := by rw [show b ^ 60 = b ^ 59 * b by ring, mul_assoc, mul_inv_cancel₀ hb0.ne', mul_one]
      _ ≤ ζ := by rw [hζ]; gcongr
  set y := ζ * b ^ 4 with hy
  have hyl : 1 ≤ y := one_le_mul_of_one_le_of_one_le hζl (one_le_pow₀ hb1)
  have hyu : y ≤ b ^ 65 := by
    calc y ≤ b ^ 61 * b ^ 4 := by rw [hy]; gcongr
      _ = _ := by ring
  -- the net
  obtain ⟨N, hN, hNc, hnet⟩ := exists_frames hℓ b97 q
  -- the constants
  set K : ℕ := ⌈(2 * b ^ 2 / ℓ + 1) ^ 2⌉₊ with hK
  have hK1 : (2 * b ^ 2 / ℓ + 1) ^ 2 ≤ K := Nat.le_ceil _
  have hK0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKu : (K : ℝ) ≤ C₁ * b ^ 4 := by
    have e1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * b ^ 2 / ℓ + 1) ^ 2)).le
    have e2 : 2 * b ^ 2 / ℓ + 1 ≤ (2 / ℓ + 1) * b ^ 2 := by
      have : 1 ≤ b ^ 2 := one_le_pow₀ hb1
      calc 2 * b ^ 2 / ℓ + 1 ≤ 2 * b ^ 2 / ℓ + b ^ 2 := by linarith
        _ = _ := by ring
    have e3 : (2 * b ^ 2 / ℓ + 1) ^ 2 ≤ (2 / ℓ + 1) ^ 2 * b ^ 4 := by
      calc _ ≤ ((2 / ℓ + 1) * b ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    have e4 : 1 ≤ b ^ 4 := one_le_pow₀ hb1
    rw [hC₁, add_mul, one_mul]; linarith
  have hk₀ : (kB ℓ b : ℝ) ≤ C₀ * b ^ 3 := Nat.floor_le (by positivity)
  have hδκ : 65 * δ ≤ κ₀ := by
    have : δ ≤ κ₀ / 65 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hyκ : y ≤ Real.exp (κ₀ * b ^ 60) := by
    calc y ≤ b ^ 65 := hyu
      _ = Real.exp ((65 : ℕ) * Real.log b) := by rw [Real.exp_nat_mul, Real.exp_log hb0]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have e1 : b ≤ b ^ 60 := le_self_pow₀ hb1 (by norm_num)
          push_cast
          calc 65 * Real.log b ≤ 65 * (δ * b) := by linarith
            _ = 65 * δ * b := by ring
            _ ≤ κ₀ * b ^ 60 := by gcongr
  have h3 := S.block_fixed hn hm hℓ (G := G) (J := J) hc₀ (by linarith : 2 ≤ b) q (N := N) (ζ := ζ)
    (B₁ := y ^ (2 * K) * Real.exp (-(b ^ 5 / 8))) hζ0.le hyl
    (bd := fun k => Real.exp (-(b ^ 5 / 8 + κ₀ * b ^ 60 * max 0 ((k : ℝ) ^ 2 / K - k)))) (fun k => (Real.exp_pos _).le)
    (hgood b hbb₂ q N hN hnet) (fun X hX hX' => Real.exp_le_exp.mpr (neg_le_neg
      (hbad G b (by linarith) (by linarith) q X K hK1 hX hX')))
    fun k => bad_factor hK0 hyl (by positivity) hyκ k
  refine h3.trans ?_
  -- the frames
  have hfr := fun τ (hτ : τ ∈ N) => S.frame_term hℓ hη (G := G) (J := J) (μ := μ) hb1 hbℓ (hN τ hτ).1 (hN τ hτ).2
    hζl (by linarith : 0 ≤ y) (hint b hbb₃)
  refine (add_le_add le_rfl (Finset.sum_le_sum hfr)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hδ1 : 130 * C₁ * δ ≤ 1 / 16 := by
    have : δ ≤ 1 / (2080 * C₁) := min_le_left _ _
    calc 130 * C₁ * δ ≤ 130 * C₁ * (1 / (2080 * C₁)) := by gcongr
      _ = _ := by field_simp; norm_num
  have hδ2 : (104 + 126 * C₀) * δ ≤ η / 8 := by
    have : δ ≤ η / (8 * (104 + 126 * C₀)) := (min_le_right _ _).trans (min_le_left _ _)
    calc (104 + 126 * C₀) * δ ≤ (104 + 126 * C₀) * (η / (8 * (104 + 126 * C₀))) := by gcongr
      _ = _ := by field_simp
  have h6 := collect (R := b ^ 4 * (rhoL ℓ * max μ 0)) b97 hη hC₀0 hC₁0 (by
      have := le_max_right μ 0; positivity) hΛ hδ1 hδ2 hδ0.le (by linarith) (by linarith) hk₀ hKu
    (by linarith : 0 < y) hyu hζ0 hζu (Nat.cast_nonneg N.card) hNc
  refine h6.trans (le_of_eq ?_)
  congr 1; ring

end SPair

end LJ.Low