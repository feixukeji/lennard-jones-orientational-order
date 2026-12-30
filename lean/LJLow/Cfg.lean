import LJLow.Tail
import LJLocal.HexExact

/-!
# Configurations with a local lower bound for the excess, and localization to squares

`IsCfg S c₀ Y δ` collects what is used about a configuration `Y` with excess `δ`: the lower bound by
pair terms and by the square integral of a local field, and the linear bound for the number of points
which are not hexagonal.  Free, frozen and periodic configurations satisfy it.  `SPair.loc` is the
localization lemma for a family of disjoint squares and small cells.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ

/-- `p ∈ Y` has exactly six neighbours within `1.3 ℓ`, and they form nearly a regular hexagon. -/
def HexS (ℓ θ : ℝ) (Y : Set Plane) (p : Plane) : Prop := ∃ ν : Fin 6 → Plane,
  (∀ k, ν k ∈ Y ∧ ν k ≠ p) ∧ (∀ q ∈ Y, q ≠ p → ‖q - p‖ ≤ 13 / 10 * ℓ → ∃ k, ν k = q) ∧
  (∀ k, |‖ν k - p‖ ^ 2 - ℓ ^ 2| ≤ θ * ℓ ^ 2) ∧
  (∀ k, |‖ν (k + 1) - ν k‖ ^ 2 - ℓ ^ 2| ≤ θ * ℓ ^ 2) ∧
  ∀ k, 0 < Local.cross (ν k - p) (ν (k + 1) - p)

/-- The half-open square with corner `q` and side `M`. -/
def Sq (q : Plane) (M : ℝ) : Set Plane := {x | ∀ i, q i ≤ x i ∧ x i < q i + M}

/-- Its points at distance at least `r` from the complement. -/
def Sqi (q : Plane) (M r : ℝ) : Set Plane := {x | ∀ i, q i + r ≤ x i ∧ x i ≤ q i + M - r}

lemma measurable_coord (i : Fin 2) : Measurable fun x : Plane => x i :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.measurable

lemma continuous_coord (i : Fin 2) : Continuous fun x : Plane => x i :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous

lemma measurableSet_Sq (q : Plane) (M : ℝ) : MeasurableSet (Sq q M) := by
  have : Sq q M = ⋂ i, (fun x : Plane => x i) ⁻¹' Ico (q i) (q i + M) := by
    ext x; simp [Sq]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_coord i measurableSet_Ico

lemma isClosed_Sqi (q : Plane) (M r : ℝ) : IsClosed (Sqi q M r) := by
  have : Sqi q M r = ⋂ i, (fun x : Plane => x i) ⁻¹' Icc (q i + r) (q i + M - r) := by
    ext x; simp [Sqi]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_coord i)

lemma Sqi_subset {q : Plane} {M r : ℝ} (hr : 0 < r) : Sqi q M r ⊆ Sq q M := fun x hx i => by
  have := hx i; constructor <;> linarith [this.1, this.2]

lemma isCompact_Sqi (q : Plane) (M r : ℝ) : IsCompact (Sqi q M r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Sqi q M r) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Plane))
    (r := (|q 0| + |M| + |r|) + (|q 1| + |M| + |r|))).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have h : ∀ i, |x i| ≤ |q i| + |M| + |r| := fun i => by
    have h1 := hx i
    have h2 := neg_abs_le (q i); have h3 := le_abs_self (q i)
    have h4 := neg_abs_le M; have h5 := le_abs_self M
    have h6 := neg_abs_le r; have h7 := le_abs_self r
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have h1 := h 0
  have h2 := h 1
  have h3 := norm_two x
  have h4 := sq_abs (x 0)
  have h5 := sq_abs (x 1)
  have h6 := abs_nonneg (x 0)
  have h7 := abs_nonneg (x 1)
  have h8 : ‖x‖ ≤ |x 0| + |x 1| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  linarith

lemma volume_Sq (q : Plane) {M : ℝ} (hM : 0 ≤ M) : volume (Sq q M) = ENNReal.ofReal (M ^ 2) := by
  have h1 : Sq q M = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (univ.pi fun i => Ico (q i) (q i + M)) := by
    ext x; simp [Sq]
  have h2 := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (s := univ.pi fun i => Ico (q i) (q i + M))
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet
  rw [h1]
  refine h2.trans ?_
  rw [Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hM]

/-- Points of the inner square are far from points outside. -/
lemma dist_Sqi {q x p : Plane} {M r : ℝ} (hx : x ∈ Sqi q M r) (hp : p ∉ Sq q M) : r ≤ ‖x - p‖ := by
  simp only [Sq, Set.mem_ofPred_eq, not_forall] at hp
  obtain ⟨i, hi⟩ := hp
  have h1 := hx i
  have h2 : |(x - p) i| ≤ ‖x - p‖ := Ker.abs_coord_le _ i
  rw [PiLp.sub_apply] at h2
  have h3 := le_abs_self (x i - p i)
  have h4 := neg_abs_le (x i - p i)
  by_cases hc : q i ≤ p i
  · have h5 : q i + M ≤ p i := by
      by_contra hlt; exact hi ⟨hc, not_le.mp hlt⟩
    linarith [h1.2]
  · push Not at hc
    linarith [h1.1]

/-- Hexagonality is determined by the points in a square around the point. -/
lemma HexS.restrict {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hθ : θ ≤ 1 / 50) {Y : Set Plane} {q p : Plane} {M r : ℝ}
    (hr : 2 * ℓ ≤ r) (hp : p ∈ Sqi q M r) (h : HexS ℓ θ Y p) : HexS ℓ θ (Y ∩ Sq q M) p := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ν, fun k => ⟨⟨(h1 k).1, ?_⟩, (h1 k).2⟩, fun q hq hne hd => h2 q hq.1 hne hd, h3, h4, h5⟩
  by_contra hc
  have h6 := dist_Sqi hp hc
  have h7 := (abs_le.mp (h3 k)).2
  rw [norm_sub_rev] at h6
  have h8 : θ * ℓ ^ 2 ≤ 1 / 50 * ℓ ^ 2 := mul_le_mul_of_nonneg_right hθ (by positivity)
  have h9 : (2 * ℓ) ^ 2 ≤ ‖ν k - p‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hr.trans h6) 2
  nlinarith [pow_pos hℓ 2]

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The energy attached to a square, formula (EQ). -/
noncomputable def En (G : Ker) (q : Plane) (M r : ℝ) (X : Finset Plane) : ℝ :=
  1 / 2 * ∑ p ∈ X.offDiag, S.w (p.1 - p.2) +
    1 / 2 * ∫ x in Sqi q M r, (∑ y ∈ X, G.F (x - y)) ^ 2

end SPair

open Classical in
/-- The number of points of `X` in the inner square which are not hexagonal. -/
noncomputable def nh (ℓ : ℝ) (q : Plane) (M r : ℝ) (X : Finset Plane) : ℕ :=
  (X.filter fun p => p ∈ Sqi q M r ∧ ¬ HexS ℓ (1 / 50) (X : Set Plane) p).card

/-- What is used about a configuration `Y` with excess `δ`. -/
structure IsCfg {m n ℓ : ℝ} (S : SPair m n ℓ) (c₀ : ℝ) (Y : Set Plane) (δ : ℝ) : Prop where
  k1 : ∀ G : Ker, G.Rapid → (∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) → G.k 0 = 0 → ∃ Γ : Plane → ℝ,
    Continuous Γ ∧ (∀ x, HasSum (fun p : Y => G.F (x - p.1)) (Γ x)) ∧
    Integrable (fun x => Γ x ^ 2) ∧
    ∀ T : Finset (Plane × Plane), (∀ q ∈ T, q.1 ∈ Y ∧ q.2 ∈ Y ∧ q.1 ≠ q.2) →
      ∑ q ∈ T, S.w (q.1 - q.2) + ∫ x, Γ x ^ 2 ≤ 2 * δ
  k2 : ∀ T : Finset Plane, (∀ p ∈ T, p ∈ Y ∧ ¬ HexS ℓ (1 / 50) Y p) → c₀ * T.card ≤ δ

lemma IsCfg.nonneg {m n ℓ : ℝ} {S : SPair m n ℓ} {c₀ δ : ℝ} {Y : Set Plane} (h : IsCfg S c₀ Y δ) :
    0 ≤ δ := by
  have := h.k2 ∅ (by simp)
  simpa using this

/-- Bound for the influence of the points outside the squares. -/
lemma tail_int_scale (k : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) {G : Ker} (hr : G.Rapid) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Y : Set Plane) (P : ℝ), 0 ≤ P →
    (∀ T : Finset (Plane × Plane), (∀ q ∈ T, q.1 ∈ Y ∧ q.2 ∈ Y ∧ q.1 ≠ q.2 ∧
      ‖q.1 - q.2‖ ≤ 9 / 10 * ℓ) → (T.card : ℝ) ≤ P) →
    ∀ b : ℝ, 1 ≤ b → ∀ M : ℝ, 0 ≤ M → ∀ Γ : Plane → ℝ, Continuous Γ →
    (∀ x, HasSum (fun p : Y => G.F (x - p.1)) (Γ x)) →
    ∀ {I : Type*} [Fintype I] (q : I → Plane) (X : I → Finset Plane),
    (∀ i, (X i : Set Plane) = Y ∩ Sq (q i) M) →
    (Pairwise fun i j => Disjoint (Sq (q i) M) (Sq (q j) M)) →
    ∑ i, ∫ x in Sqi (q i) M b, (Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2 ≤
      C * (b ^ (k * 2))⁻¹ * (Fintype.card I * M ^ 2 + P) := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := dcy_sq_int hℓ
  obtain ⟨C₂, hC₂, h2⟩ := hr (k + 4)
  refine ⟨C₂ ^ 2 * C₁.toReal, by positivity, fun Y P hP0 hP b hb M hM Γ hΓ hs I _ q X hX hd => ?_⟩
  have hb0 : 0 < b := by linarith
  set B : ℝ := C₂ * (b ^ k)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  set D : Plane → ℝ≥0∞ := fun x => ∑' p : Y, ENNReal.ofReal (dcy 4 (x - p.1)) with hD
  -- pointwise bound
  have hpt : ∀ i, ∀ x ∈ Sqi (q i) M b,
      ENNReal.ofReal ((Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2) ≤ ENNReal.ofReal (B ^ 2) * D x ^ 2 := by
    intro i x hx
    have e1 : HasSum (fun p : Y => if p.1 ∈ X i then G.F (x - p.1) else 0)
        (∑ y ∈ X i, G.F (x - y)) := by
      have h3 : HasSum (fun p : Y => if p.1 ∈ X i then G.F (x - p.1) else 0)
          (∑ p ∈ (X i).subtype (· ∈ Y), if p.1 ∈ X i then G.F (x - p.1) else 0) :=
        hasSum_sum_of_ne_finset_zero fun p hp => ite_eq_right fun h => hp (Finset.mem_subtype.mpr h)
      rw [Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_subtype.mp hp)] at h3
      rwa [Finset.sum_subtype_of_mem (fun y => G.F (x - y)) fun y hy => by
        have : y ∈ (X i : Set Plane) := hy
        rw [hX i] at this; exact this.1] at h3
    have e2 : HasSum (fun p : Y => if p.1 ∈ X i then 0 else G.F (x - p.1))
        (Γ x - ∑ y ∈ X i, G.F (x - y)) := by
      refine ((hs x).sub e1).congr_fun fun p => ?_
      by_cases h : p.1 ∈ X i <;> simp [h]
    have e3 : ‖Γ x - ∑ y ∈ X i, G.F (x - y)‖ₑ ≤ ENNReal.ofReal B * D x := by
      rw [← e2.tsum_eq]
      refine enorm_tsum_le_tsum_enorm.trans ?_
      rw [hD]
      dsimp only
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun p => ?_
      by_cases h : p.1 ∈ X i
      · simp [h]
      · rw [ite_eq_right h, ← ENNReal.ofReal_mul hB0, Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp : p.1 ∉ Sq (q i) M := fun hc => h (by
          have : p.1 ∈ (X i : Set Plane) := by rw [hX i]; exact ⟨p.2, hc⟩
          exact this)
        have h4 := dist_Sqi hx hp
        have h5 := dcy_far (r := (↑(k+4:ℕ) : ℝ)) (s := 4) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hb0.le h4
        have h6 := (h2 (x - p.1)).1
        have h7 : (1 + b) ^ (-((↑(k+4:ℕ) : ℝ) - 4)) ≤ (b ^ k)⁻¹ := by
          rw [show -((↑(k+4:ℕ) : ℝ) - 4) = -(k : ℝ) by push_cast; ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hb0.le (by linarith) k)
        calc |G.F (x - p.1)| ≤ C₂ * dcy (↑(k+4:ℕ)) (x - p.1) := h6
          _ ≤ C₂ * ((b ^ k)⁻¹ * dcy 4 (x - p.1)) := mul_le_mul_of_nonneg_left
              (h5.trans (mul_le_mul_of_nonneg_right h7 (dcy_pos _ _).le)) hC₂
          _ = _ := by rw [hB]; ring
    calc ENNReal.ofReal ((Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2) =
          ‖Γ x - ∑ y ∈ X i, G.F (x - y)‖ₑ ^ 2 := by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ (ENNReal.ofReal B * D x) ^ 2 := pow_le_pow_left' e3 2
      _ = _ := by rw [mul_pow, ENNReal.ofReal_pow hB0]
  set U : Set Plane := ⋃ i, Sqi (q i) M b with hU
  have hdi : Pairwise fun i j => Disjoint (Sqi (q i) M b) (Sqi (q j) M b) :=
    fun i j hij => (hd hij).mono (Sqi_subset hb0) (Sqi_subset hb0)
  have hvol : volume U ≤ ENNReal.ofReal (Fintype.card I * M ^ 2) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => measure_mono (Sqi_subset hb0)).trans (le_of_eq ?_)
    simp only [volume_Sq _ hM]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  have hcont : ∀ i, Continuous fun x => (Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2 := fun i =>
    (hΓ.sub (continuous_finsetSum _ fun y _ =>
      G.continuous_F.comp (continuous_id.sub continuous_const))).pow 2
  have key : ENNReal.ofReal (∑ i, ∫ x in Sqi (q i) M b, (Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2) ≤
      ENNReal.ofReal (B ^ 2) * (C₁ * (ENNReal.ofReal (Fintype.card I * M ^ 2) + ENNReal.ofReal P)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _]
    calc ∑ i, ENNReal.ofReal (∫ x in Sqi (q i) M b, (Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2)
        ≤ ∑ i, ∫⁻ x in Sqi (q i) M b, ENNReal.ofReal (B ^ 2) * D x ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [ofReal_integral_eq_lintegral_ofReal
            ((hcont i).continuousOn.integrableOn_compact (isCompact_Sqi _ _ _))
            (Eventually.of_forall fun x => sq_nonneg _)]
          exact setLIntegral_mono' (isClosed_Sqi _ _ _).measurableSet fun x hx => hpt i x hx
      _ = ∫⁻ x in U, ENNReal.ofReal (B ^ 2) * D x ^ 2 := by
          rw [hU, lintegral_iUnion (fun i => (isClosed_Sqi _ _ _).measurableSet) hdi, tsum_fintype]
      _ = ENNReal.ofReal (B ^ 2) * ∫⁻ x in U, D x ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine mul_le_mul_right ((h1 Y (ENNReal.ofReal P) (fun T hT => ?_) U).trans
            (mul_le_mul_right (add_le_add hvol le_rfl) _)) _
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hP T hT)
  have e : ENNReal.ofReal (B ^ 2) * (C₁ * (ENNReal.ofReal (Fintype.card I * M ^ 2) +
      ENNReal.ofReal P)) = ENNReal.ofReal (B ^ 2 * (C₁.toReal * (Fintype.card I * M ^ 2 + P))) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hC₁, ENNReal.ofReal_add (by positivity) hP0]
  rw [e] at key
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key).trans (le_of_eq ?_)
  rw [hB, mul_pow, inv_pow, ← pow_mul]; ring

/-- The original choice of square and margin for the free energy estimate. -/
lemma tail_int {ℓ : ℝ} (hℓ : 0 < ℓ) {G : Ker} (hr : G.Rapid) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Y : Set Plane) (P : ℝ), 0 ≤ P →
    (∀ T : Finset (Plane × Plane), (∀ q ∈ T, q.1 ∈ Y ∧ q.2 ∈ Y ∧ q.1 ≠ q.2 ∧
      ‖q.1 - q.2‖ ≤ 9 / 10 * ℓ) → (T.card : ℝ) ≤ P) →
    ∀ b : ℝ, 1 ≤ b → ∀ Γ : Plane → ℝ, Continuous Γ →
    (∀ x, HasSum (fun p : Y => G.F (x - p.1)) (Γ x)) →
    ∀ {I : Type*} [Fintype I] (q : I → Plane) (X : I → Finset Plane),
    (∀ i, (X i : Set Plane) = Y ∩ Sq (q i) (b ^ 2)) →
    (Pairwise fun i j => Disjoint (Sq (q i) (b ^ 2)) (Sq (q j) (b ^ 2))) →
    ∑ i, ∫ x in Sqi (q i) (b ^ 2) b, (Γ x - ∑ y ∈ X i, G.F (x - y)) ^ 2 ≤
      C * (b ^ 120)⁻¹ * (Fintype.card I * b ^ 4 + P) := by
  obtain ⟨C,hC,h⟩ := tail_int_scale 60 hℓ hr
  refine ⟨C,hC,fun Y P hp he b hb Γ hΓ hs I _ q X hX hd => ?_⟩
  have hu := h Y P hp he b hb (b^2) (sq_nonneg _) Γ hΓ hs q X hX hd
  rw [← pow_mul b 2 2] at hu
  exact hu

end LJ.Low
