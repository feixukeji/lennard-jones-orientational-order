import LJLow.Frame

/-!
# Configurations of a square and frames

A configuration of a square has large energy, or it has few points, or it fits one of polynomially many
lattice frames.  This gives a pointwise bound for the Boltzmann factor of a square.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ
open LJ.Local (lat lat_sub)

/-! ### Frames -/

open Classical in
/-- The sites of a frame in the inner square. -/
noncomputable def fA (ℓ : ℝ) (q : Plane) (b : ℝ) (p g : Plane) : Finset Site :=
  (Finset.Icc (-⌈4 * b ^ 2 / ℓ⌉) ⌈4 * b ^ 2 / ℓ⌉ ×ˢ Finset.Icc (-⌈4 * b ^ 2 / ℓ⌉) ⌈4 * b ^ 2 / ℓ⌉).filter
    fun v => p + lat g v ∈ Sqi q (b ^ 2) (7 * b)

lemma mem_fA {ℓ : ℝ} (hℓ : 0 < ℓ) {q : Plane} {b : ℝ} (hb : 0 < b) {p g : Plane} (hp : p ∈ Sq q (b ^ 2))
    (hg : ‖g‖ = ℓ) {v : Site} : v ∈ fA ℓ q b p g ↔ p + lat g v ∈ Sqi q (b ^ 2) (7 * b) := by
  classical
  unfold fA
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hp' : p ∈ Sqi q (b ^ 2) 0 := fun i => by
    have := hp i; constructor <;> linarith [this.1, this.2]
  have h1 := norm_sub_le_Sqi le_rfl (Sqi_mono (by linarith) h) hp'
  rw [add_sub_cancel_left] at h1
  have h2 := le_norm_lat g v
  rw [hg] at h2
  have h3 : |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ 4 * b ^ 2 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have key : ∀ a : ℤ, |(a : ℝ)| ≤ 4 * b ^ 2 / ℓ → a ∈ Finset.Icc (-⌈4 * b ^ 2 / ℓ⌉) ⌈4 * b ^ 2 / ℓ⌉ := fun a ha => by
    have h4 : (|a| : ℤ) ≤ ⌈4 * b ^ 2 / ℓ⌉ := by
      have : ((|a| : ℤ) : ℝ) ≤ (⌈4 * b ^ 2 / ℓ⌉ : ℝ) := by push_cast; exact ha.trans (Int.le_ceil _)
      exact_mod_cast this
    exact Finset.mem_Icc.mpr (abs_le.mp h4)
  exact Finset.mem_product.mpr ⟨key _ (by linarith [abs_nonneg (v.2 : ℝ)]), key _ (by linarith [abs_nonneg (v.1 : ℝ)])⟩

open Classical in
/-- An isometry which maps the triangular lattice to the lattice of `g`. -/
noncomputable def isoOf (ℓ : ℝ) (g : Plane) : Plane ≃ₗᵢ[ℝ] Plane :=
  if h : ∃ O : Plane ≃ₗᵢ[ℝ] Plane, ∀ v, lat g v = O (triPoint ℓ v) then h.choose else LinearIsometryEquiv.refl ℝ Plane

lemma isoOf_spec {ℓ : ℝ} (hℓ : 0 < ℓ) {g : Plane} (hg : ‖g‖ = ℓ) (v : Site) : lat g v = isoOf ℓ g (triPoint ℓ v) := by
  have h := lat_isometry hℓ hg
  unfold isoOf; rw [dite_eq_left h]; exact h.choose_spec v

/-- Distinct sites of a frame. -/
lemma lat_far {ℓ : ℝ} (hℓ : 0 < ℓ) {g : Plane} (hg : ‖g‖ = ℓ) {v w : Site} (h : v ≠ w) : ℓ ≤ ‖lat g v - lat g w‖ := by
  rw [← lat_sub, isoOf_spec hℓ hg, LinearIsometryEquiv.norm_map]
  exact norm_triPoint_pos hℓ (sub_ne_zero.mpr h)

/-- A net of frames. -/
lemma exists_frames {ℓ : ℝ} (hℓ : 0 < ℓ) {b : ℝ} (hb : 97 ≤ b) (q : Plane) : ∃ N : Finset (Plane × Plane),
    (∀ τ ∈ N, τ.1 ∈ Sq q (b ^ 2) ∧ ‖τ.2‖ = ℓ) ∧ (N.card : ℝ) ≤ b ^ 104 ∧
      ∀ x g : Plane, x ∈ Sq q (b ^ 2) → ‖g‖ = ℓ →
        ∃ τ ∈ N, ‖x - τ.1‖ ≤ (b ^ 23)⁻¹ / 2 ∧ ‖g - τ.2‖ ≤ (b ^ 23)⁻¹ * ℓ / (16 * b ^ 2) := by
  classical
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨N₁, h1, h2, h3⟩ := exists_net (E := Sq q (b ^ 2)) (q := q) (R := b ^ 2) (r := (b ^ 23)⁻¹ / 2)
    (by positivity) (by positivity) subset_rfl
  obtain ⟨N₂, h4, h5, h6⟩ := exists_net (E := {g : Plane | ‖g‖ = ℓ}) (q := !₂[-ℓ, -ℓ]) (R := 3 * ℓ)
    (r := (b ^ 23)⁻¹ * ℓ / (16 * b ^ 2)) (by positivity) (by positivity) fun g hg i => by
      have a := (Ker.abs_coord_le g i).trans (le_of_eq hg)
      rw [abs_le] at a
      fin_cases i <;> constructor <;> simp at a ⊢ <;> linarith [a.1, a.2]
  refine ⟨N₁ ×ˢ N₂, fun τ hτ => ?_, ?_, fun x g hx hg => ?_⟩
  · obtain ⟨a, c⟩ := Finset.mem_product.mp hτ
    exact ⟨h1 a, h4 c⟩
  · have b25 : 1 ≤ b ^ 25 := one_le_pow₀ hb1
    have e1 : 2 * b ^ 2 / ((b ^ 23)⁻¹ / 2) + 1 ≤ 97 * b ^ 25 := by
      have : 2 * b ^ 2 / ((b ^ 23)⁻¹ / 2) = 4 * b ^ 25 := by field_simp; ring
      rw [this]; linarith
    have e2 : 2 * (3 * ℓ) / ((b ^ 23)⁻¹ * ℓ / (16 * b ^ 2)) + 1 ≤ 97 * b ^ 25 := by
      have : 2 * (3 * ℓ) / ((b ^ 23)⁻¹ * ℓ / (16 * b ^ 2)) = 96 * b ^ 25 := by field_simp; ring
      rw [this]; linarith
    have e3 : 97 * b ^ 25 ≤ b ^ 26 := by
      rw [show b ^ 26 = b * b ^ 25 by ring]; gcongr
    rw [Finset.card_product]
    push_cast
    calc (N₁.card : ℝ) * N₂.card ≤ (b ^ 26) ^ 2 * (b ^ 26) ^ 2 := by
          refine mul_le_mul (h2.trans ?_) (h5.trans ?_) (Nat.cast_nonneg _) (by positivity)
          · exact pow_le_pow_left₀ (by positivity) (e1.trans e3) 2
          · exact pow_le_pow_left₀ (by positivity) (e2.trans e3) 2
      _ = _ := by ring
  · obtain ⟨y, hy, hy'⟩ := h3 x hx
    obtain ⟨g', hg', hg''⟩ := h6 g hg
    exact ⟨(y, g'), Finset.mem_product.mpr ⟨hy, hg'⟩, hy', hg''⟩

/-! ### The energy of a square -/

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The energy of a square at the scale `b`. -/
noncomputable def Fq (G : Ker) (c₀ b : ℝ) (q : Plane) (X : Finset Plane) : ℝ :=
  (b ^ 60 - 3 * b ^ 30) * S.En G q (b ^ 2) b X + c₀ / 2 * b ^ 30 * nh ℓ q (b ^ 2) (2 * b) X

/-- Configurations of low energy. -/
def Good (b : ℝ) (q : Plane) (X : Finset Plane) : Prop :=
  nh ℓ q (b ^ 2) (2 * b) X = 0 ∧ ∀ p ∈ X.offDiag, S.w (p.1 - p.2) ≤ (b ^ 55)⁻¹

lemma sum_w_nonneg (X : Finset Plane) : 0 ≤ ∑ p ∈ X.offDiag, S.w (p.1 - p.2) :=
  Finset.sum_nonneg fun _ hp => S.w_nonneg (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)

lemma En_ge (G : Ker) (q : Plane) (M r : ℝ) (X : Finset Plane) :
    1 / 2 * ∑ p ∈ X.offDiag, S.w (p.1 - p.2) ≤ S.En G q M r X := by
  unfold En
  have : 0 ≤ ∫ x in Sqi q M r, (∑ y ∈ X, G.F (x - y)) ^ 2 := integral_nonneg fun x => sq_nonneg _
  linarith

lemma beta_half {b : ℝ} (hb : 2 ≤ b) : b ^ 60 / 2 ≤ b ^ 60 - 3 * b ^ 30 := by
  have h1 : (6 : ℝ) ≤ b ^ 30 := by
    calc (6 : ℝ) ≤ 2 ^ 30 := by norm_num
      _ ≤ b ^ 30 := by gcongr
  have h2 : 0 < b ^ 30 := by positivity
  rw [show b ^ 60 = b ^ 30 * b ^ 30 by ring]
  nlinarith

lemma Fq_nonneg {c₀ b : ℝ} (hc₀ : 0 < c₀) (hb : 2 ≤ b) (G : Ker) (q : Plane) (X : Finset Plane) :
    0 ≤ S.Fq G c₀ b q X := by
  have h1 := beta_half hb
  have h2 : 0 ≤ S.En G q (b ^ 2) b X := le_trans (by linarith [S.sum_w_nonneg X]) (S.En_ge G q (b ^ 2) b X)
  have h3 : 0 ≤ b ^ 60 := by positivity
  unfold Fq
  exact add_nonneg (mul_nonneg (by linarith) h2) (by positivity)

/-- Configurations of high energy. -/
lemma Fq_bad (hℓ : 0 < ℓ) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (G : Ker) (b : ℝ), 2 ≤ b → c₀⁻¹ ≤ b →
    ∀ (q : Plane) (X : Finset Plane) (K : ℕ), (2 * b ^ 2 / ℓ + 1) ^ 2 ≤ K → (X : Set Plane) ⊆ Sq q (b ^ 2) →
      ¬ S.Good b q X → b ^ 5 / 8 + κ₀ * b ^ 60 * max 0 ((X.card : ℝ) ^ 2 / K - X.card) ≤ S.Fq G c₀ b q X := by
  obtain ⟨w₀, hw₀, hlow⟩ := S.low
  refine ⟨w₀ / 8, by positivity, fun G b hb hbc q X K hK hX hbad => ?_⟩
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  set W := ∑ p ∈ X.offDiag, S.w (p.1 - p.2) with hW
  have hW0 : 0 ≤ W := S.sum_w_nonneg X
  have h1 := S.pairs_ge hℓ hw₀ (fun x hx hx' => hlow x hx hx') (by positivity : 0 ≤ b ^ 2) hK hX
  have h2 : w₀ * max 0 ((X.card : ℝ) ^ 2 / K - X.card) ≤ W := by
    rcases max_cases (0 : ℝ) ((X.card : ℝ) ^ 2 / K - X.card) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · rwa [mul_zero]
    · exact h1
  have h3 := S.En_ge G q (b ^ 2) b X
  have h4 := beta_half hb
  have hB : 0 < b ^ 60 := by positivity
  have h5 : b ^ 60 / 4 * W ≤ (b ^ 60 - 3 * b ^ 30) * S.En G q (b ^ 2) b X := by
    calc b ^ 60 / 4 * W = b ^ 60 / 2 * (1 / 2 * W) := by ring
      _ ≤ (b ^ 60 - 3 * b ^ 30) * S.En G q (b ^ 2) b X :=
          mul_le_mul h4 h3 (by positivity) (by linarith)
  have h6 : b ^ 5 / 8 ≤ b ^ 60 / 8 * W + c₀ / 2 * b ^ 30 * nh ℓ q (b ^ 2) (2 * b) X := by
    unfold Good at hbad
    rw [not_and_or] at hbad
    rcases hbad with h | h
    · have h7 : (1 : ℝ) ≤ nh ℓ q (b ^ 2) (2 * b) X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have h8 : 1 ≤ c₀ * b := by rwa [← div_le_iff₀' hc₀, one_div]
      have h9 : b ^ 5 ≤ b ^ 29 := pow_le_pow_right₀ hb1 (by norm_num)
      have h10 : b ^ 29 ≤ c₀ * b ^ 30 := by
        calc b ^ 29 = 1 * b ^ 29 := (one_mul _).symm
          _ ≤ c₀ * b * b ^ 29 := mul_le_mul_of_nonneg_right h8 (pow_nonneg hb0.le _)
          _ = _ := by ring
      have h11 : c₀ / 2 * b ^ 30 * 1 ≤ c₀ / 2 * b ^ 30 * nh ℓ q (b ^ 2) (2 * b) X := by gcongr
      have h12 : 0 ≤ b ^ 60 / 8 * W := mul_nonneg (div_nonneg hB.le (by norm_num)) hW0
      have h13 : 0 < b ^ 5 := by positivity
      linarith
    · push Not at h
      obtain ⟨p, hp, hpw⟩ := h
      have h7 : S.w (p.1 - p.2) ≤ W := Finset.single_le_sum (f := fun p : Plane × Plane => S.w (p.1 - p.2))
        (fun q hq => S.w_nonneg (sub_ne_zero.mpr (Finset.mem_offDiag.mp hq).2.2)) hp
      have h8 : b ^ 60 / 8 * (b ^ 55)⁻¹ ≤ b ^ 60 / 8 * W :=
        mul_le_mul_of_nonneg_left (hpw.le.trans h7) (div_nonneg hB.le (by norm_num))
      have h9 : b ^ 60 / 8 * (b ^ 55)⁻¹ = b ^ 5 / 8 := by field_simp
      have h10 : 0 ≤ c₀ / 2 * b ^ 30 * nh ℓ q (b ^ 2) (2 * b) X := by positivity
      linarith
  unfold Fq
  have h7 : w₀ / 8 * b ^ 60 * max 0 ((X.card : ℝ) ^ 2 / K - X.card) ≤ b ^ 60 / 8 * W := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ b ^ 60 / 8)
    linarith
  linarith

/-! ### Fitting -/

/-- Configurations of low energy fit the frames near the frame of the structure lemma. -/
lemma fit (hℓ : 0 < ℓ) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ (q : Plane) (X : Finset Plane),
    (X : Set Plane) ⊆ Sq q (b ^ 2) → S.Good b q X →
    (∀ p ∈ X, ∀ p' ∈ X, p ≠ p' → 9 / 10 * ℓ < ‖p - p'‖) ∧
    ∀ x₀ ∈ X, x₀ ∈ Sqi q (b ^ 2) (6 * b) → ∃ g : Plane, ‖g‖ = ℓ ∧ ∀ p' g' : Plane, p' ∈ Sq q (b ^ 2) → ‖g'‖ = ℓ →
      ‖x₀ - p'‖ ≤ (b ^ 23)⁻¹ / 2 → ‖g - g'‖ ≤ (b ^ 23)⁻¹ * ℓ / (16 * b ^ 2) →
      (∀ v, p' + lat g' v ∈ Sqi q (b ^ 2) (7 * b) → ∃ y ∈ X, ‖y - (p' + lat g' v)‖ ≤ 2 * (b ^ 23)⁻¹) ∧
      ∀ y ∈ X, y ∈ Sqi q (b ^ 2) (8 * b) → ∃ v, p' + lat g' v ∈ Sqi q (b ^ 2) (7 * b) ∧
        ‖y - (p' + lat g' v)‖ ≤ 2 * (b ^ 23)⁻¹ := by
  obtain ⟨b₁, hb₁, h⟩ := S.struct_low hℓ
  refine ⟨b₁, hb₁, fun b hb q X hX hgood => ?_⟩
  obtain ⟨h1, h2⟩ := h b hb q X hgood.1 hgood.2
  refine ⟨h1, fun x₀ hx₀ hx₀i => ?_⟩
  obtain ⟨g, hg, h3, h4⟩ := h2 x₀ hx₀ hx₀i
  have hb1 : 1 ≤ b := hb₁.trans hb
  have hb0 : 0 < b := by linarith
  set ω := (b ^ 23)⁻¹ with hω
  have hω0 : 0 < ω := by positivity
  have hω1 : ω ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
  refine ⟨g, hg, fun p' g' hp' hg' hxp hgg => ?_⟩
  -- comparison of the frames
  have hcmp : ∀ v : ℤ × ℤ, |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ 8 * b ^ 2 / ℓ →
      ‖(x₀ + lat g v) - (p' + lat g' v)‖ ≤ ω := fun v hv => by
    have e : (x₀ + lat g v) - (p' + lat g' v) = (x₀ - p') + lat (g - g') v := by rw [lat_sub_left]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h5 := norm_lat_le (g - g') v
    have h6 : (|(v.1 : ℝ)| + |(v.2 : ℝ)|) * ‖g - g'‖ ≤ 8 * b ^ 2 / ℓ * (ω * ℓ / (16 * b ^ 2)) := by gcongr
    have h7 : 8 * b ^ 2 / ℓ * (ω * ℓ / (16 * b ^ 2)) = ω / 2 := by field_simp; norm_num
    linarith
  have hin : ∀ y, y ∈ Sq q (b ^ 2) → y ∈ Sqi q (b ^ 2) 0 := fun y hy i => by
    have := hy i; constructor <;> linarith [this.1, this.2]
  have hbb : b ≤ b ^ 2 := le_self_pow₀ hb1 two_ne_zero
  refine ⟨fun v hv => ?_, fun y hy hyi => ?_⟩
  · have h5 := norm_sub_le_Sqi le_rfl (Sqi_mono (by linarith) hv) (hin p' hp')
    rw [add_sub_cancel_left] at h5
    have h6 := le_norm_lat g' v
    rw [hg'] at h6
    have h7 := hcmp v (by rw [le_div_iff₀ hℓ]; nlinarith)
    have h8 := Sqi_near hv h7
    obtain ⟨y, hy, hy'⟩ := h3 v (Sqi_mono (by linarith) h8)
    refine ⟨y, hy, ?_⟩
    calc ‖y - (p' + lat g' v)‖ = ‖(y - (x₀ + lat g v)) + ((x₀ + lat g v) - (p' + lat g' v))‖ := by
          congr 1; abel
      _ ≤ ω + ω := (norm_add_le _ _).trans (add_le_add hy' h7)
      _ = _ := by ring
  · obtain ⟨v, hv⟩ := h4 y hy (Sqi_mono (by linarith) hyi)
    have h5 := norm_sub_le_Sqi le_rfl (hin y (hX hy)) (hin x₀ (hX hx₀))
    have h6 := le_norm_lat g v
    rw [hg] at h6
    have h8 : ‖lat g v‖ ≤ 2 * b ^ 2 + ω := by
      calc ‖lat g v‖ = ‖(y - x₀) - (y - (x₀ + lat g v))‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h5 hv)
    have h7 := hcmp v (by rw [le_div_iff₀ hℓ]; nlinarith)
    have h9 : ‖y - (p' + lat g' v)‖ ≤ 2 * ω := by
      calc ‖y - (p' + lat g' v)‖ = ‖(y - (x₀ + lat g v)) + ((x₀ + lat g v) - (p' + lat g' v))‖ := by
            congr 1; abel
        _ ≤ ω + ω := (norm_add_le _ _).trans (add_le_add hv h7)
        _ = _ := by ring
    refine ⟨v, ?_, h9⟩
    refine Sqi_mono ?_ (Sqi_near hyi (t := 2 * ω) (by rwa [norm_sub_rev]))
    have : ω ≤ b / 2 := by
      have k1 : ω ≤ b⁻¹ := inv_anti₀ hb0 (le_self_pow₀ hb1 (by norm_num))
      by_cases h2b : 2 ≤ b
      · linarith
      · -- the inner square is empty for small `b`
        exfalso
        have := hyi 0
        have h10 : b ^ 2 ≤ 2 * b := by nlinarith [not_le.mp h2b]
        linarith [this.1, this.2]
    linarith

/-- The Boltzmann factor of the displacements of a frame. -/
noncomputable def Hf (G : Ker) (J b : ℝ) (q p : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) {κ : Type} [Fintype κ] [DecidableEq κ]
    (z : κ → Site) : (κ → Plane) → ℝ≥0∞ :=
  {η : κ → Plane | ∀ v, η v ∈ Metric.closedBall (0 : Plane) (2 * (b ^ 23)⁻¹)}.indicator fun η =>
    ENNReal.ofReal (Real.exp (-((b ^ 60 - 3 * b ^ 30) / 2) * (co η ⬝ᵥ S.TM G J z (dom q p O b) *ᵥ co η)))

lemma measurable_Hf (G : Ker) (J b : ℝ) (q p : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) {κ : Type} [Fintype κ]
    [DecidableEq κ] (z : κ → Site) : Measurable (S.Hf G J b q p O z) := by
  refine Measurable.indicator ?_ (measurableSet_pi Metric.isClosed_closedBall.measurableSet)
  refine Continuous.measurable (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ?_)))
  exact continuous_co.dotProduct (continuous_const.matrix_mulVec continuous_co)

lemma Hf_ne_top (G : Ker) (J b : ℝ) (q p : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) {κ : Type} [Fintype κ]
    [DecidableEq κ] (z : κ → Site) (η : κ → Plane) : S.Hf G J b q p O z η ≠ ⊤ := by
  unfold Hf
  classical
  rw [Set.indicator_apply]
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- The number of points which are not controlled by a frame. -/
noncomputable def kB (ℓ b : ℝ) : ℕ := ⌊(8 * (20 + 3 / 2 * ℓ) / ℓ ^ 2) * b ^ 3⌋₊

omit S in
/-- Separated points near the boundary. -/
lemma card_le_kB (hℓ : 0 < ℓ) {b r : ℝ} (hb : 1 ≤ b) (hbℓ : 20 + ℓ ≤ b) (hr0 : 0 ≤ r) (hr : r ≤ 10 * b) {q : Plane}
    {T : Finset Plane} (hT : ∀ p ∈ T, p ∈ Sq q (b ^ 2) ∧ p ∉ Sqi q (b ^ 2) r)
    (hsep : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → 9 / 10 * ℓ < ‖p - p'‖) : T.card ≤ kB ℓ b := by
  have h1 := card_strip_le hℓ hr0 (by nlinarith) hT hsep
  refine Nat.le_floor ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h2 : 2 * b ^ 2 * (2 * r + 3 / 2 * ℓ) ≤ 2 * b ^ 2 * ((20 + 3 / 2 * ℓ) * b) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  calc (T.card : ℝ) * ℓ ^ 2 = 4 * (T.card * (ℓ ^ 2 / 4)) := by ring
    _ ≤ 4 * (2 * b ^ 2 * ((20 + 3 / 2 * ℓ) * b)) := by linarith
    _ = _ := by ring

/-- **The pointwise bound for low energies.** -/
theorem good_bound (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {c₀ : ℝ} (hc₀ : 0 < c₀) {G : Ker} (hr : G.Rapid)
    (hG : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (hG0 : G.k 0 = 0) (J : ℝ) : ∃ b₁ : ℝ, 97 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ q : Plane,
    ∀ N : Finset (Plane × Plane), (∀ τ ∈ N, τ.1 ∈ Sq q (b ^ 2) ∧ ‖τ.2‖ = ℓ) →
    (∀ x g : Plane, x ∈ Sq q (b ^ 2) → ‖g‖ = ℓ → ∃ τ ∈ N, ‖x - τ.1‖ ≤ (b ^ 23)⁻¹ / 2 ∧
      ‖g - τ.2‖ ≤ (b ^ 23)⁻¹ * ℓ / (16 * b ^ 2)) →
    ∀ (k : ℕ) (x : Fin k → Plane), Function.Injective x → (∀ i, x i ∈ Sq q (b ^ 2)) → S.Good b q (im x) →
      k ≤ kB ℓ b ∨ ∃ τ ∈ N, k ≤ (fA ℓ q b τ.1 τ.2).card + kB ℓ b ∧ ∃ σ : ↥(fA ℓ q b τ.1 τ.2) ↪ Fin k,
        ENNReal.ofReal (Real.exp (-S.Fq G c₀ b q (im x))) ≤ ENNReal.ofReal (Real.exp 1) *
          S.Hf G J b q τ.1 (isoOf ℓ τ.2) (Subtype.val : ↥(fA ℓ q b τ.1 τ.2) → Site)
            (fun v => (isoOf ℓ τ.2).symm (x (σ v) - (τ.1 + isoOf ℓ τ.2 (triPoint ℓ v.1)))) := by
  classical
  obtain ⟨b₁, hb₁, hfit⟩ := S.fit hℓ
  obtain ⟨C, b₂, hC, hb₂, hen⟩ := S.energy_low hn hm hℓ hr hG hG0 J
  refine ⟨max (max 97 b₁) (max (max b₂ C) (max (20 + ℓ) (max (16 / ℓ) (8 * (1 + ℓ) ^ 2 / ℓ ^ 2)))),
    (le_max_left _ _).trans (le_max_left _ _), fun b hb q N hN hnet k x hx hxq hgood => ?_⟩
  have b97 : 97 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hbb₁ : b₁ ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbb₂ : b₂ ≤ b := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbC : C ≤ b := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
  have hbℓ : 20 + ℓ ≤ b := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
  have hbℓ' : 16 / ℓ ≤ b := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hb
  have hbℓ'' : 8 * (1 + ℓ) ^ 2 / ℓ ^ 2 ≤ b := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hb
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  set X := im x with hX
  have hXc : X.card = k := by rw [hX, card_im hx, Fintype.card_fin]
  have hXq : (X : Set Plane) ⊆ Sq q (b ^ 2) := fun y hy => by
    obtain ⟨i, rfl⟩ := mem_im.mp (Finset.mem_coe.mp hy); exact hxq i
  obtain ⟨hsep, hfr⟩ := hfit b hbb₁ q X hXq hgood
  by_cases hin : ∃ x₀ ∈ X, x₀ ∈ Sqi q (b ^ 2) (6 * b)
  swap
  · -- no point in the inner square
    left
    push Not at hin
    rw [← hXc]
    exact card_le_kB hℓ hb1 hbℓ (by positivity) (by linarith) (fun p hp => ⟨hXq hp, hin p hp⟩) hsep
  right
  obtain ⟨x₀, hx₀, hx₀i⟩ := hin
  obtain ⟨g, hg, hfr'⟩ := hfr x₀ hx₀ hx₀i
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hnet x₀ g (hXq hx₀) hg
  obtain ⟨hp', hg'⟩ := hN τ hτ
  obtain ⟨hA, hB⟩ := hfr' τ.1 τ.2 hp' hg' hτ1 hτ2
  set p := τ.1 with hp
  set O := isoOf ℓ τ.2 with hO
  have hOs : ∀ v, lat τ.2 v = O (triPoint ℓ v) := isoOf_spec hℓ hg'
  set ω := (b ^ 23)⁻¹ with hω
  have hω0 : 0 < ω := by positivity
  have hωb : ω ≤ b⁻¹ := inv_anti₀ hb0 (le_self_pow₀ hb1 (by norm_num))
  have hbinv : b⁻¹ ≤ ℓ / 16 := by
    have := inv_anti₀ (by positivity) hbℓ'
    rwa [inv_div] at this
  have hωℓ : 4 * ω < 9 / 10 * ℓ := by linarith
  have hmem : ∀ v, v ∈ fA ℓ q b p τ.2 ↔ p + lat τ.2 v ∈ Sqi q (b ^ 2) (7 * b) := fun v => mem_fA hℓ hb0 hp' hg'
  -- the points of the frame
  have hP : ∀ v : ↥(fA ℓ q b p τ.2), ∃ i, ‖x i - (p + lat τ.2 v.1)‖ ≤ 2 * ω := fun v => by
    obtain ⟨y, hy, hy'⟩ := hA v.1 ((hmem v.1).mp v.2)
    obtain ⟨i, rfl⟩ := mem_im.mp hy
    exact ⟨i, hy'⟩
  choose σ hσ using hP
  have hσi : Function.Injective σ := fun v w h => by
    by_contra hne
    have h1 := lat_far hℓ hg' fun h' => hne (Subtype.ext h')
    have h2 : lat τ.2 v.1 - lat τ.2 w.1 = (x (σ w) - (p + lat τ.2 w.1)) - (x (σ v) - (p + lat τ.2 v.1)) := by
      rw [h]; abel
    rw [h2] at h1
    have h3 := (norm_sub_le _ _).trans (add_le_add (hσ w) (hσ v))
    linarith
  -- the other points
  have hout : ∀ y ∈ X, y ∈ Sqi q (b ^ 2) (8 * b) → ∃ v, x (σ v) = y := fun y hy hyi => by
    obtain ⟨v, hv, hv'⟩ := hB y hy hyi
    refine ⟨⟨v, (hmem v).mpr hv⟩, ?_⟩
    by_contra hne
    have h1 := hsep _ (mem_im.mpr ⟨_, rfl⟩ : x (σ ⟨v, (hmem v).mpr hv⟩) ∈ X) y hy hne
    have h2 : x (σ ⟨v, (hmem v).mpr hv⟩) - y =
        (x (σ ⟨v, (hmem v).mpr hv⟩) - (p + lat τ.2 v)) - (y - (p + lat τ.2 v)) := by abel
    rw [h2] at h1
    have h3 := (norm_sub_le _ _).trans (add_le_add (hσ ⟨v, (hmem v).mpr hv⟩) hv')
    linarith
  refine ⟨τ, hτ, ?_, ⟨σ, hσi⟩, ?_⟩
  · -- the number of points
    set T := X \ Finset.univ.image fun v => x (σ v) with hT
    have h1 : T.card ≤ kB ℓ b := by
      refine card_le_kB hℓ hb1 hbℓ (r := 8 * b) (by positivity) (by linarith) (q := q) (fun y hy => ?_) fun y hy y' hy' hne =>
        hsep y (Finset.mem_sdiff.mp hy).1 y' (Finset.mem_sdiff.mp hy').1 hne
      obtain ⟨hyX, hyn⟩ := Finset.mem_sdiff.mp hy
      refine ⟨hXq hyX, fun hyi => hyn ?_⟩
      obtain ⟨v, hv⟩ := hout y hyX hyi
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩
    have h2 : (Finset.univ.image fun v => x (σ v)).card ≤ (fA ℓ q b p τ.2).card := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe]
    have h3 := Finset.le_card_sdiff (Finset.univ.image fun v => x (σ v)) X
    rw [hXc] at h3
    have h4 : k - (Finset.univ.image fun v => x (σ v)).card ≤ T.card := h3
    change k ≤ (fA ℓ q b p τ.2).card + kB ℓ b
    omega
  · -- the energy
    set η : ↥(fA ℓ q b p τ.2) → Plane := fun v => O.symm (x (σ v) - (p + O (triPoint ℓ v.1))) with hη
    have hPη : ∀ v, p + O (triPoint ℓ v.1 + η v) = x (σ v) := fun v => by
      rw [hη]; dsimp only; rw [map_add, O.apply_symm_apply]; abel
    have hηn : ∀ v, ‖η v‖ ≤ 2 * ω := fun v => by
      rw [hη]; dsimp only; rw [LinearIsometryEquiv.norm_map, ← hOs]; exact hσ v
    have hcard5 : (X.card : ℝ) ≤ b ^ 5 := by
      have h1 := card_mul_le (T := X) (s := ℓ / 2) (U := Sq q (b ^ 2 + ℓ / 2)) (by positivity)
        (fun p hp p' hp' hne => lt_of_le_of_lt (by linarith) (hsep p hp p' hp' hne)) fun y hy z hz i => by
          have h2 := hXq hy i; have h3 := hz i
          constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      rw [volume_Sq _ (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      have h3 : (b ^ 2 + ℓ / 2) ^ 2 ≤ (1 + ℓ) ^ 2 * b ^ 4 := by
        have : b ^ 2 + ℓ / 2 ≤ (1 + ℓ) * b ^ 2 := by nlinarith [one_le_pow₀ hb1 (n := 2)]
        calc (b ^ 2 + ℓ / 2) ^ 2 ≤ ((1 + ℓ) * b ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
      have h4 : (X.card : ℝ) ≤ 8 * (1 + ℓ) ^ 2 / ℓ ^ 2 * b ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg (1 + ℓ)) (by positivity : 0 ≤ b ^ 4)]
      calc (X.card : ℝ) ≤ 8 * (1 + ℓ) ^ 2 / ℓ ^ 2 * b ^ 4 := h4
        _ ≤ b * b ^ 4 := by gcongr
        _ = _ := by ring
    have h1 := hen b hbb₂ q p O (z := (Subtype.val : ↥(fA ℓ q b p τ.2) → Site)) Subtype.val_injective η hηn X
      (fun v w h => by
        dsimp only at h
        rw [hPη, hPη] at h
        exact hσi (hx h)) (fun v => by rw [hPη]; exact mem_im.mpr ⟨_, rfl⟩)
      (fun u hu => ⟨⟨u, (hmem u).mpr (by rw [hOs]; exact Sqi_mono (by linarith) hu)⟩, rfl⟩)
      (fun y hy hyi => by
        obtain ⟨v, hv⟩ := hout y hy hyi
        exact ⟨v, by rw [hPη]; exact hv⟩) hcard5
    change _ ≤ _ * S.Hf G J b q p O _ η
    unfold Hf
    rw [Set.indicator_of_mem (show η ∈ {η : ↥(fA ℓ q b p τ.2) → Plane | ∀ v, η v ∈ Metric.closedBall (0 : Plane) (2 * ω)}
      from fun v => mem_closedBall_zero_iff.mpr (hηn v)), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h2 := beta_half (by linarith : 2 ≤ b)
    set t := b ^ 60 - 3 * b ^ 30 with ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) h2
    have htb : t ≤ b ^ 60 := by rw [ht]; linarith [(by positivity : 0 < b ^ 30)]
    have h3 := mul_le_mul_of_nonneg_left h1 ht0.le
    have h4 : t * (C * (b ^ 64)⁻¹) ≤ 1 := by
      calc t * (C * (b ^ 64)⁻¹) ≤ b ^ 60 * (b * (b ^ 64)⁻¹) := by gcongr
        _ = (b ^ 3)⁻¹ := by field_simp
        _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
    have h5 : 0 ≤ c₀ / 2 * b ^ 30 * nh ℓ q (b ^ 2) (2 * b) X := by positivity
    unfold Fq
    rw [← ht]
    set E := S.En G q (b ^ 2) b X
    set Tq := co η ⬝ᵥ S.TM G J (Subtype.val : ↥(fA ℓ q b p τ.2) → Site) (dom q p O b) *ᵥ co η
    have h6 : t * (1 / 2 * Tq - C * (b ^ 64)⁻¹) = t / 2 * Tq - t * (C * (b ^ 64)⁻¹) := by ring
    rw [h6] at h3
    linarith

end SPair

end LJ.Low
