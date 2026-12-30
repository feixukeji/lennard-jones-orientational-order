import LJLow.CrLimit

/-!
# Section 11.1. Variance and Cramér–Rao from the score moments

This separates the integration-by-parts step from its consequences. We use
the unnormalised Boltzmann integrals of the paper throughout.
-/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement

variable {N : ℕ} {Λ : Set Plane} {U A : (Fin N → Plane) → ℝ} {β c : ℝ}

/-- The weighted moments required for the variance expansion. -/
structure ScoreMoments (β : ℝ) (Λ : Set Plane) {N : ℕ} (U A : (Fin N → Plane) → ℝ) : Prop where
  first : IntegrableOn (fun x => A x * Real.exp (-β * U x)) (confs Λ N)
  second : IntegrableOn (fun x => A x ^ 2 * Real.exp (-β * U x)) (confs Λ N)
  mixed : IntegrableOn (fun x => (U x - mean β Λ U U) * A x * Real.exp (-β * U x)) (confs Λ N)
  zero : mean β Λ U A = 0

/-- A centred score can be subtracted at any scale t. -/
lemma score_mean (E : Ens Λ U c) (hβ : 0 < β) (h : ScoreMoments β Λ U A) (t : ℝ) :
    mean β Λ U (fun x => β * (U x - c) - t * A x) = β * (mean β Λ U U - c) := by
  have h0 : IntegrableOn (fun x => Real.exp (-β * U x)) (confs Λ N) := by simpa using E.int_mom hβ 0
  have h1 : IntegrableOn (fun x => U x * Real.exp (-β * U x)) (confs Λ N) := by simpa using E.int_mom hβ 1
  have he : (fun x => (β * (U x - c) - t * A x) * Real.exp (-β * U x)) =
      fun x => β * (U x * Real.exp (-β * U x) - c * Real.exp (-β * U x)) -
        t * (A x * Real.exp (-β * U x)) := by funext x; ring
  have hz := h.zero
  unfold mean at hz ⊢
  have hpos := (E.integral_pos hβ.le).ne'
  rw [div_eq_zero_iff] at hz
  rw [he, integral_sub ((h1.sub' (h0.const_mul c)).const_mul β) (h.first.const_mul t),
    integral_const_mul, integral_const_mul, integral_sub h1 (h0.const_mul c), integral_const_mul,
    hz.resolve_right hpos, mul_zero, sub_zero]
  rw [mul_div_assoc, sub_div, mul_div_cancel_right₀ _ hpos]

lemma score_variance (E : Ens Λ U c) (hβ : 0 < β) (h : ScoreMoments β Λ U A) (t : ℝ) :
    varOf β Λ U (fun x => β * (U x - c) - t * A x) =
      β ^ 2 * variance β Λ U - 2 * t * (β * mean β Λ U (fun x => (U x - mean β Λ U U) * A x)) +
        t ^ 2 * mean β Λ U (fun x => A x ^ 2) := by
  unfold varOf
  rw [score_mean E hβ h]
  let u := mean β Λ U U
  have hi := (E.shift u).integrable_pow hβ 2
  have he : (fun x => (β * (U x - c) - t * A x - β * (u - c)) ^ 2 * Real.exp (-β * U x)) =
      fun x => (β ^ 2 * ((U x - u) ^ 2 * Real.exp (-β * U x)) -
        (2 * t * β) * ((U x - u) * A x * Real.exp (-β * U x))) +
        t ^ 2 * (A x ^ 2 * Real.exp (-β * U x)) := by funext x; ring
  unfold variance
  unfold u at he hi
  rw [mean, he, integral_add ((hi.const_mul _).sub' (h.mixed.const_mul _)) (h.second.const_mul _),
    integral_sub (hi.const_mul _) (h.mixed.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [mean]
  ring

lemma score_second (E : Ens Λ U c) (hβ : 0 < β) (h : ScoreMoments β Λ U A) (t : ℝ) :
    IntegrableOn (fun x => (β * (U x - c) - t * A x) ^ 2 * Real.exp (-β * U x)) (confs Λ N) := by
  have h1 := (E.integrable_pow hβ 2).const_mul (β ^ 2)
  have h2 := h.second.const_mul (t ^ 2)
  have h3 := (h.mixed.add (h.first.const_mul (mean β Λ U U - c))).const_mul (2 * β * t)
  apply ((h1.add h2).sub h3).congr
  exact Eventually.of_forall fun x => by simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma varOf_nonneg (β : ℝ) (Λ : Set Plane) {N : ℕ} (U f : (Fin N → Plane) → ℝ) :
    0 ≤ varOf β Λ U f :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- Discriminant form of Cauchy–Schwarz, including the degenerate case. -/
private lemma score_discriminant {u b d : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ u - 2 * t * d + t ^ 2 * b) : d ^ 2 ≤ u * b := by
  rcases hb.eq_or_lt with h0 | hp
  · subst b
    by_cases hd : d = 0
    · simp [hd]
    · have he : 2 * ((u + 1) / (2 * d)) * d = u + 1 := by field_simp
      linarith [h ((u + 1) / (2 * d))]
  · have hh := h (d / b)
    field_simp at hh
    linarith

/-- The two consequences of Lemma 11.1, with the two integration-by-parts
identities supplied as inputs. -/
theorem score_identities (E : Ens Λ U c) (hβ : 0 < β) (h : ScoreMoments β Λ U A)
    {D H : ℝ} (hD : β * mean β Λ U (fun x => (U x - mean β Λ U U) * A x) = D)
    (hH : mean β Λ U (fun x => A x ^ 2) = H) :
    D ^ 2 ≤ β ^ 2 * variance β Λ U * H ∧
    varOf β Λ U (fun x => β * (U x - c) - 1 / 2 * A x) = β ^ 2 * variance β Λ U - D + H / 4 := by
  have hb : 0 ≤ H := by
    rw [← hH]
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (E.integral_pos hβ.le).le
  constructor
  · refine score_discriminant hb fun t => ?_
    rw [← hD, ← hH, ← score_variance E hβ h t]
    exact varOf_nonneg _ _ _ _
  · rw [score_variance E hβ h, hD, hH]
    ring

lemma score_triangle {v w b d β : ℝ} (hβ : 0 < β) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : d ^ 2 ≤ β ^ 2 * v * b) (he : w = β ^ 2 * v - d + b / 4) :
    β * √v ≤ √w + √(b / 4) := by
  have hd : d ≤ 2 * (β * √v) * √(b / 4) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (by positivity : 0 ≤ b / 4)]
    linarith
  rw [← sub_le_iff_le_add]
  apply Real.le_sqrt_of_sq_le
  rw [sub_sq, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (by positivity : 0 ≤ b / 4)]
  linarith

/-- The finite-volume step of Corollary 11.7. The boundary error d is
shared between the divergence and second moment bounds. -/
theorem score_bounds (E : Ens Λ U c) (hβ : 0 < β) (h : ScoreMoments β Λ U A)
    {η d : ℝ}
    (hD : (2 - η / 2) * N - d ≤ β * mean β Λ U (fun x => (U x - mean β Λ U U) * A x))
    (hA : mean β Λ U (fun x => A x ^ 2) ≤ 4 * ((1 + η / 2) * N + d)) (hη : 0 ≤ η) (hd : 0 ≤ d) :
    let W := fun x => β * (U x - c) - 1 / 2 * A x
    IntegrableOn (fun x => W x ^ 2 * Real.exp (-β * U x)) (confs Λ N) ∧
    varOf β Λ U W ≤ β ^ 2 * variance β Λ U - (1 - η) * N + 2 * d ∧
    β * √(variance β Λ U) ≤ √(varOf β Λ U W) + √((1 + η) * N + 2 * d) := by
  obtain ⟨hcs, he⟩ := score_identities E hβ h rfl rfl
  have ha : 0 ≤ mean β Λ U (fun x => A x ^ 2) :=
    div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (E.integral_pos hβ.le).le
  refine ⟨score_second E hβ h _, by linarith, ?_⟩
  exact (score_triangle hβ (E.evar_nonneg hβ) ha hcs he).trans
    (add_le_add_right (Real.sqrt_le_sqrt (by linarith [mul_nonneg hη (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])) _)

end LJ.Low
