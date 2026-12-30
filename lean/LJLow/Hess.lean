import LJLow.Taylor
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Hessian of `w` at the lattice points

For `p ∈ L \ 0` the function `w = V - h` has a zero of second order at `p`.  Its Hessian `S.Q p` is a
nonnegative form with Gaussian decay, it is at least `c ⟨p, ζ⟩²` if `|p| = ℓ`, and `∑_{p ∈ L} ∇²h(p) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LJ.Low

open LJ
open OAI.SharpPlanar (b b_pos)

lemma le_zero_of_small {D C t₀ : ℝ} (ht : 0 < t₀) (h : ∀ t, 0 < t → t ≤ t₀ → D ≤ C * t) : D ≤ 0 := by
  by_contra hD
  push Not at hD
  set t := min t₀ (D / (2 * (|C| + 1))) with ht'
  have h0 : 0 < t := lt_min ht (by positivity)
  have h1 := h t h0 (min_le_left _ _)
  have h2 : C * t ≤ |C| * (D / (2 * (|C| + 1))) :=
    mul_le_mul (le_abs_self C) (min_le_right _ _) h0.le (abs_nonneg _)
  have h3 : |C| * (D / (2 * (|C| + 1))) ≤ D / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg C]
  linarith

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The Hessian of `w`. -/
noncomputable def Q (v : Plane) : Matrix (Fin 2) (Fin 2) ℝ := HV m n v - S.K.ddF v

lemma Q_symm (v : Plane) : (S.Q v).transpose = S.Q v := by
  unfold Q; rw [Matrix.transpose_sub, HV_symm, Ker.ddF_symm]

lemma Q_neg (v : Plane) : S.Q (-v) = S.Q v := by unfold Q; rw [HV_neg, Ker.ddF_neg]

section

variable (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

include hn hm hℓ

/-- Expansion of `w` away from the origin. -/
lemma w_taylor : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ζ : Plane, ℓ ≤ ‖v‖ → ‖ζ‖ ≤ ℓ / 4 →
    |S.w (v + ζ) - S.w v - (LV m n v ζ - S.K.dF v ζ) - bf (S.Q v) ζ ζ / 2| ≤ C * ‖ζ‖ ^ 3 := by
  obtain ⟨C1, hC1, h1⟩ := V_taylor hn hm hℓ
  obtain ⟨C2, hC2, h2⟩ := S.K.taylor
  refine ⟨C1 + C2, by positivity, fun v ζ hv hζ => ?_⟩
  have a1 := h1 v ζ hv hζ
  have a2 := h2 v ζ
  have a3 : C1 * dcy n v * ‖ζ‖ ^ 3 ≤ C1 * ‖ζ‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC1 (dcy_le_one (by linarith) v)) (by positivity)
  have e : S.w (v + ζ) - S.w v - (LV m n v ζ - S.K.dF v ζ) - bf (S.Q v) ζ ζ / 2 =
      (Gen.V m n ‖v + ζ‖ - Gen.V m n ‖v‖ - LV m n v ζ - bf (HV m n v) ζ ζ / 2) -
      (S.K.F (v + ζ) - S.K.F v - S.K.dF v ζ - bf (S.K.ddF v) ζ ζ / 2) := by
    unfold w Q; rw [bf_sub_mat]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  exact add_le_add (a1.trans a3) a2

omit hn hm in
lemma add_ne_zero' {v ζ : Plane} (hv : ℓ ≤ ‖v‖) (hζ : ‖ζ‖ ≤ ℓ / 4) : v + ζ ≠ 0 := by
  intro h
  have h3 : ‖v‖ = ‖ζ‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
  linarith

/-- The first derivative vanishes. -/
lemma lin_zero {p : ℤ × ℤ} (hp : p ≠ 0) (ζ : Plane) :
    LV m n (triPoint ℓ p) ζ = S.K.dF (triPoint ℓ p) ζ := by
  obtain ⟨C, hC, h⟩ := S.w_taylor hn hm hℓ
  have hv := norm_triPoint_pos hℓ hp
  set v := triPoint ℓ p with hvd
  have key : ∀ η : Plane, 0 ≤ LV m n v η - S.K.dF v η := fun η => by
    have h1 : ∀ t : ℝ, 0 < t → t ≤ ℓ / 4 / (‖η‖ + 1) →
        -(LV m n v η - S.K.dF v η) ≤
          (|bf (S.Q v) η η / 2| + C * ‖η‖ ^ 3 * (ℓ / 4 / (‖η‖ + 1))) * t := fun t ht ht1 => by
      have hs : ‖t • η‖ ≤ ℓ / 4 := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        rw [le_div_iff₀ (by positivity)] at ht1
        nlinarith [norm_nonneg η]
      have h2 := (abs_le.mp (h v (t • η) hv hs)).2
      have h3 := S.w_nonneg (add_ne_zero' hℓ hv hs)
      rw [hvd, S.w_lattice hp, ← hvd, LV_smul, Ker.dF_smul, bf_smul, norm_smul,
        Real.norm_of_nonneg ht.le] at h2
      have h4 := le_abs_self (bf (S.Q v) η η / 2)
      have h5 : t ^ 2 * (bf (S.Q v) η η / 2) ≤ t ^ 2 * |bf (S.Q v) η η / 2| :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
      have h6 : C * (t * ‖η‖) ^ 3 ≤ t ^ 2 * (C * ‖η‖ ^ 3 * (ℓ / 4 / (‖η‖ + 1))) := by
        have : C * (t * ‖η‖) ^ 3 = t ^ 2 * (C * ‖η‖ ^ 3 * t) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 (by positivity)) (sq_nonneg t)
      have h7 : t * -(LV m n v η - S.K.dF v η) ≤
          t * ((|bf (S.Q v) η η / 2| + C * ‖η‖ ^ 3 * (ℓ / 4 / (‖η‖ + 1))) * t) := by
        nlinarith
      exact le_of_mul_le_mul_left h7 ht
    have := le_zero_of_small (by positivity) h1
    linarith
  have h1 := key ζ
  have h2 := key ((-1 : ℝ) • ζ)
  rw [LV_smul, Ker.dF_smul] at h2
  linarith

/-- Expansion of `w` at a lattice point. -/
lemma w_taylor' : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℤ × ℤ) (ζ : Plane), p ≠ 0 → ‖ζ‖ ≤ ℓ / 4 →
    |S.w (triPoint ℓ p + ζ) - bf (S.Q (triPoint ℓ p)) ζ ζ / 2| ≤ C * ‖ζ‖ ^ 3 := by
  obtain ⟨C, hC, h⟩ := S.w_taylor hn hm hℓ
  refine ⟨C, hC, fun p ζ hp hζ => ?_⟩
  have h1 := h _ ζ (norm_triPoint_pos hℓ hp) hζ
  rwa [S.w_lattice hp, S.lin_zero hn hm hℓ hp, sub_self, sub_zero, sub_zero] at h1

lemma Q_nonneg {p : ℤ × ℤ} (hp : p ≠ 0) (ζ : Plane) : 0 ≤ bf (S.Q (triPoint ℓ p)) ζ ζ := by
  obtain ⟨C, hC, h⟩ := S.w_taylor' hn hm hℓ
  have hv := norm_triPoint_pos hℓ hp
  have h1 : ∀ t : ℝ, 0 < t → t ≤ ℓ / 4 / (‖ζ‖ + 1) →
      -(bf (S.Q (triPoint ℓ p)) ζ ζ / 2) ≤ C * ‖ζ‖ ^ 3 * t := fun t ht ht1 => by
    have hs : ‖t • ζ‖ ≤ ℓ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      rw [le_div_iff₀ (by positivity)] at ht1
      nlinarith [norm_nonneg ζ]
    have h2 := (abs_le.mp (h p (t • ζ) hp hs)).2
    have h3 := S.w_nonneg (add_ne_zero' hℓ hv hs)
    rw [bf_smul, norm_smul, Real.norm_of_nonneg ht.le] at h2
    have h7 : t ^ 2 * -(bf (S.Q (triPoint ℓ p)) ζ ζ / 2) ≤ t ^ 2 * (C * ‖ζ‖ ^ 3 * t) := by nlinarith
    exact le_of_mul_le_mul_left h7 (by positivity)
  have := le_zero_of_small (by positivity) h1
  linarith

/-- Gaussian upper bounds for `w` near the lattice points and for its Hessian. -/
theorem w_upper : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (∀ (p : ℤ × ℤ) (ζ : Plane), p ≠ 0 → ‖ζ‖ ≤ ℓ / 4 →
      S.w (triPoint ℓ p + ζ) ≤ C * Real.exp (-c * ‖triPoint ℓ p‖ ^ 2) * ‖ζ‖ ^ 2) ∧
    ∀ (p : ℤ × ℤ) (ζ : Plane), p ≠ 0 →
      bf (S.Q (triPoint ℓ p)) ζ ζ ≤ C * Real.exp (-c * ‖triPoint ℓ p‖ ^ 2) * ‖ζ‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := S.w_taylor' hn hm hℓ
  obtain ⟨G, c, hc, hG⟩ := S.gap
  -- `w (v + ζ) ≤ |G| e^{-3 c' |v|²}`
  set c' := c * (3 / 16) with hc'
  have hc0 : 0 < c' := by positivity
  have h1 : ∀ (p : ℤ × ℤ) (ζ : Plane), p ≠ 0 → ‖ζ‖ ≤ ℓ / 4 →
      S.w (triPoint ℓ p + ζ) ≤ |G| * Real.exp (-c' * ‖triPoint ℓ p‖ ^ 2) ^ 3 := fun p ζ hp hζ => by
    have hv := norm_triPoint_pos hℓ hp
    have h2 : 3 / 4 * ‖triPoint ℓ p‖ ≤ ‖triPoint ℓ p + ζ‖ := by
      have := norm_sub_norm_le (triPoint ℓ p) (-ζ)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    have h3 := hG (triPoint ℓ p + ζ) (by linarith)
    refine h3.trans (mul_le_mul (le_abs_self _) ?_ (Real.exp_pos _).le (abs_nonneg _))
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hc']
    have h4 := pow_le_pow_left₀ (by positivity) h2 2
    push_cast
    nlinarith
  -- the Hessian
  set B := 2 * (|G| * (16 / ℓ ^ 2) + C * (ℓ / 4)) with hB
  have hB0 : 0 ≤ B := by positivity
  have h2 : ∀ (p : ℤ × ℤ) (ζ : Plane), p ≠ 0 →
      bf (S.Q (triPoint ℓ p)) ζ ζ ≤ B * Real.exp (-c' * ‖triPoint ℓ p‖ ^ 2) * ‖ζ‖ ^ 2 := by
    intro p ζ hp
    set E := Real.exp (-c' * ‖triPoint ℓ p‖ ^ 2) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖triPoint ℓ p‖])
    by_cases hz : ζ = 0
    · subst hz
      have : bf (S.Q (triPoint ℓ p)) 0 0 = 0 := by simp [bf_eq]
      rw [this, norm_zero]; simp
    have hz0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
    set t := ℓ / 4 * E / ‖ζ‖ with ht
    have ht0 : 0 < t := by positivity
    have hs : ‖t • ζ‖ = ℓ / 4 * E := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, ht]; field_simp
    have hs1 : ‖t • ζ‖ ≤ ℓ / 4 := by rw [hs]; exact mul_le_of_le_one_right (by positivity) hE1
    have h3 := (abs_le.mp (h p (t • ζ) hp hs1)).1
    have h4 := h1 p (t • ζ) hp hs1
    rw [bf_smul, hs] at h3
    have h5 : t ^ 2 * ‖ζ‖ ^ 2 = (ℓ / 4 * E) ^ 2 := by rw [ht]; field_simp
    have h6 : t ^ 2 * bf (S.Q (triPoint ℓ p)) ζ ζ ≤ t ^ 2 * (B * E * ‖ζ‖ ^ 2) := by
      have e1 : t ^ 2 * (B * E * ‖ζ‖ ^ 2) = 2 * (|G| * E ^ 3) + 2 * (C * (ℓ / 4 * E) ^ 3) := by
        calc t ^ 2 * (B * E * ‖ζ‖ ^ 2) = B * E * (t ^ 2 * ‖ζ‖ ^ 2) := by ring
          _ = _ := by rw [h5, hB]; field_simp; ring
      rw [e1]; linarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  refine ⟨|G| * (16 / ℓ ^ 2) + B + C * (ℓ / 4) + 1, c', by positivity, hc0, fun p ζ hp hζ => ?_,
    fun p ζ hp => (h2 p ζ hp).trans ?_⟩
  · set E := Real.exp (-c' * ‖triPoint ℓ p‖ ^ 2) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖triPoint ℓ p‖])
    have hr : 0 ≤ ‖ζ‖ ^ 2 := sq_nonneg _
    by_cases hcase : ℓ / 4 * E ≤ ‖ζ‖
    · have h3 := h1 p ζ hp hζ
      have h4 : E ^ 2 ≤ 16 / ℓ ^ 2 * ‖ζ‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hcase 2
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      have h5 : |G| * E ^ 3 ≤ |G| * (16 / ℓ ^ 2) * E * ‖ζ‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ |G| * E)
        calc |G| * E ^ 3 = |G| * E * E ^ 2 := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have h6 : 0 ≤ (B + C * (ℓ / 4) + 1) * E * ‖ζ‖ ^ 2 := by positivity
      calc _ ≤ _ := h3.trans h5
        _ ≤ _ := by linarith
    · push Not at hcase
      have h3 := (abs_le.mp (h p ζ hp hζ)).2
      have h4 := h2 p ζ hp
      have h5 : C * ‖ζ‖ ^ 3 ≤ C * (ℓ / 4) * E * ‖ζ‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcase.le (by positivity : 0 ≤ C * ‖ζ‖ ^ 2)
        calc C * ‖ζ‖ ^ 3 = C * ‖ζ‖ ^ 2 * ‖ζ‖ := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have h6 : 0 ≤ (|G| * (16 / ℓ ^ 2) + 1) * E * ‖ζ‖ ^ 2 := by positivity
      have h7 : 0 ≤ B * E * ‖ζ‖ ^ 2 := by positivity
      linarith
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (sq_nonneg _)
    have : 0 ≤ |G| * (16 / ℓ ^ 2) + C * (ℓ / 4) := by positivity
    linarith

/-- The Hessian at the nearest neighbours. -/
theorem Q_near : ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ × ℤ) (ζ : Plane), ‖triPoint ℓ p‖ = ℓ →
    c * (inner ℝ (triPoint ℓ p) ζ) ^ 2 ≤ bf (S.Q (triPoint ℓ p)) ζ ζ := by
  obtain ⟨C, hC, h⟩ := S.w_taylor' hn hm hℓ
  obtain ⟨c, hc, hq⟩ := S.quad
  refine ⟨8 * c / ℓ ^ 4, by positivity, fun p ζ hpℓ => ?_⟩
  have hp : p ≠ 0 := by rintro rfl; rw [triPoint_zero', norm_zero] at hpℓ; linarith
  set v := triPoint ℓ p with hv
  set σ := inner ℝ v ζ with hσ
  have hσ1 : |σ| ≤ ℓ * ‖ζ‖ := by have := abs_real_inner_le_norm v ζ; rwa [hpℓ] at this
  set t₀ := ℓ / 200 / (‖ζ‖ + 1) with ht₀
  have hz := norm_nonneg ζ
  have ht₀0 : 0 < t₀ := by positivity
  have h1 : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      4 * c / ℓ ^ 4 * σ ^ 2 - bf (S.Q v) ζ ζ / 2 ≤
        (C * ‖ζ‖ ^ 3 + 4 * c / ℓ ^ 4 * |σ| * ‖ζ‖ ^ 2) * t := fun t ht ht1 => by
    have htz : t * ‖ζ‖ ≤ ℓ / 200 := by
      rw [ht₀, le_div_iff₀ (by positivity)] at ht1; nlinarith
    have hs' : ‖t • ζ‖ = t * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hs : ‖t • ζ‖ ≤ ℓ / 4 := by rw [hs']; linarith
    have h2 := (abs_le.mp (h p (t • ζ) hp hs)).2
    have e1 : ‖v + t • ζ‖ ^ 2 / ℓ ^ 2 - 1 = (2 * t * σ + (t * ‖ζ‖) ^ 2) / ℓ ^ 2 := by
      rw [norm_add_sq_real, hpℓ, inner_smul_right, hs', ← hσ]; field_simp; ring
    have h3 : |‖v + t • ζ‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 := by
      rw [e1, abs_div, abs_of_pos (by positivity : 0 < ℓ ^ 2), div_le_iff₀ (by positivity)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (t * ‖ζ‖)), abs_of_pos (by positivity : 0 < 2 * t)]
      have a1 : 2 * t * |σ| ≤ 2 * (ℓ / 200) * ℓ := by
        calc 2 * t * |σ| ≤ 2 * t * (ℓ * ‖ζ‖) := mul_le_mul_of_nonneg_left hσ1 (by positivity)
          _ = 2 * (t * ‖ζ‖) * ℓ := by ring
          _ ≤ _ := by gcongr
      have a2 : (t * ‖ζ‖) ^ 2 ≤ (ℓ / 200) ^ 2 := pow_le_pow_left₀ (by positivity) htz 2
      nlinarith [sq_nonneg ℓ]
    have h4 := hq (v + t • ζ) h3
    have h5 : Gen.V m n ‖v + t • ζ‖ - S.K.F (v + t • ζ) = S.w (v + t • ζ) := rfl
    rw [h5, e1] at h4
    rw [bf_smul, hs'] at h2
    have h6 : 4 * c / ℓ ^ 4 * (t ^ 2 * σ ^ 2) - 4 * c / ℓ ^ 4 * (t ^ 3 * |σ| * ‖ζ‖ ^ 2) ≤
        c * ((2 * t * σ + (t * ‖ζ‖) ^ 2) / ℓ ^ 2) ^ 2 := by
      have e2 : c * ((2 * t * σ + (t * ‖ζ‖) ^ 2) / ℓ ^ 2) ^ 2 = 4 * c / ℓ ^ 4 * (t ^ 2 * σ ^ 2) +
          4 * c / ℓ ^ 4 * (t ^ 3 * σ * ‖ζ‖ ^ 2) + c / ℓ ^ 4 * (t * ‖ζ‖) ^ 4 := by field_simp; ring
      rw [e2]
      have a3 : -(t ^ 3 * |σ| * ‖ζ‖ ^ 2) ≤ t ^ 3 * σ * ‖ζ‖ ^ 2 := by
        have := neg_abs_le σ
        have h7 : 0 ≤ t ^ 3 * ‖ζ‖ ^ 2 := by positivity
        nlinarith
      have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 4 * c / ℓ ^ 4)
      have a5 : 0 ≤ c / ℓ ^ 4 * (t * ‖ζ‖) ^ 4 := by positivity
      linarith
    have h7 : t ^ 2 * (4 * c / ℓ ^ 4 * σ ^ 2 - bf (S.Q v) ζ ζ / 2) ≤
        t ^ 2 * ((C * ‖ζ‖ ^ 3 + 4 * c / ℓ ^ 4 * |σ| * ‖ζ‖ ^ 2) * t) := by
      have e3 : t ^ 2 * ((C * ‖ζ‖ ^ 3 + 4 * c / ℓ ^ 4 * |σ| * ‖ζ‖ ^ 2) * t) =
          C * (t * ‖ζ‖) ^ 3 + 4 * c / ℓ ^ 4 * (t ^ 3 * |σ| * ‖ζ‖ ^ 2) := by ring
      rw [e3]; linarith
    exact le_of_mul_le_mul_left h7 (by positivity)
  have h2 := le_zero_of_small ht₀0 h1
  have e : 8 * c / ℓ ^ 4 * σ ^ 2 = 2 * (4 * c / ℓ ^ 4 * σ ^ 2) := by ring
  rw [e]; linarith

omit hn hm hℓ in
/-- A nonnegative form bounded by `B |ζ|²` has entries bounded by `B`. -/
lemma entries_le {M : Matrix (Fin 2) (Fin 2) ℝ} (hs : M.transpose = M) {B : ℝ}
    (h0 : ∀ ζ : Plane, 0 ≤ bf M ζ ζ) (h1 : ∀ ζ : Plane, bf M ζ ζ ≤ B * ‖ζ‖ ^ 2) (i j : Fin 2) :
    |M i j| ≤ B := by
  have hs' : M 1 0 = M 0 1 := congrFun (congrFun hs 0) 1
  have a0 := h0 !₂[1, 0]
  have a1 := h1 !₂[1, 0]
  have b0 := h0 !₂[0, 1]
  have b1 := h1 !₂[0, 1]
  have c0 := h0 !₂[1, 1]
  have c1 := h0 !₂[1, -1]
  rw [norm_two] at a1 b1
  simp only [bf_eq, hs', Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1 b0 b1 c0 c1
  norm_num at a0 a1 b0 b1 c0 c1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hs'] <;> rw [abs_le] <;>
    constructor <;> linarith

/-- Decay of the Hessian of `w`. -/
theorem Q_bound : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ p : ℤ × ℤ, p ≠ 0 → ∀ i j,
    |S.Q (triPoint ℓ p) i j| ≤ C * Real.exp (-c * ‖triPoint ℓ p‖ ^ 2) := by
  obtain ⟨C, c, hC, hc, -, h⟩ := S.w_upper hn hm hℓ
  exact ⟨C, c, hC, hc, fun p hp i j => entries_le (S.Q_symm _) (S.Q_nonneg hn hm hℓ hp)
    (fun ζ => h p ζ hp) i j⟩

lemma summable_Q (i j : Fin 2) : Summable fun p : NZ => |S.Q (triPoint ℓ p.1) i j| := by
  obtain ⟨C, c, hC, hc, h⟩ := S.Q_bound hn hm hℓ
  obtain ⟨D, hD, h1⟩ := exp_le_dcy hc n
  refine Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => (h p.1 p.2 i j).trans ?_)
    (((summable_dcy_zero hℓ hn).subtype _).mul_left (C * D))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 _) hC.le

omit S in
lemma summable_HV (i j : Fin 2) : Summable fun p : NZ => |HV m n (triPoint ℓ p.1) i j| := by
  obtain ⟨C, hC, h⟩ := HV_bound hn hm hℓ
  exact Summable.of_nonneg_of_le (fun p => abs_nonneg _)
    (fun p => h _ (norm_triPoint_pos hℓ p.2) i j) (((summable_dcy_zero hℓ hn).subtype _).mul_left C)

lemma summable_ddF (i j : Fin 2) : Summable fun p : ℤ × ℤ => S.K.ddF (triPoint ℓ p) i j := by
  refine summable_of_nz ?_
  have h1 := (summable_HV hn hm hℓ i j).of_abs.sub (S.summable_Q hn hm hℓ i j).of_abs
  refine h1.congr fun p => ?_
  simp [Q]

/-- The lattice sum of the Hessians of `h` vanishes. -/
theorem sum_ddF (i j : Fin 2) : ∑' p : ℤ × ℤ, S.K.ddF (triPoint ℓ p) i j = 0 := by
  -- second differences
  have key : ∀ ζ : Plane, ∑' p : ℤ × ℤ, bf (S.K.ddF (triPoint ℓ p)) ζ ζ = 0 := by
    intro ζ
    obtain ⟨C, c, hC, hc, h, -⟩ := S.w_upper hn hm hℓ
    obtain ⟨D, hD, h1⟩ := exp_le_dcy hc n
    obtain ⟨C1, hC1, hV⟩ := V_taylor hn hm hℓ
    obtain ⟨C2, hC2, hH⟩ := HV_bound hn hm hℓ
    obtain ⟨C3, hC3, hK⟩ := S.K.taylor
    set f : ℝ → ℤ × ℤ → ℝ := fun t p => (S.K.F (triPoint ℓ p + t • ζ) + S.K.F (triPoint ℓ p - t • ζ) -
      2 * S.K.F (triPoint ℓ p)) / t ^ 2 with hf
    set B : ℝ := 2 * (C1 * (‖ζ‖ ^ 3) + 2 * C2 * ‖ζ‖ ^ 2) + 2 * (C * D * ‖ζ‖ ^ 2) with hB
    have hB0 : 0 ≤ B := by positivity
    set B' : ℝ := (∫ ξ, |S.K.k ξ|) with hB'
    -- the sums vanish
    have h0 : ∀ t : ℝ, ∑' p, f t p = 0 := fun t => by
      have a1 := S.poisson hn hm hℓ (t • ζ)
      have a2 := S.poisson hn hm hℓ (-(t • ζ))
      have a3 := S.poisson hn hm hℓ 0
      have a4 := (((a1.add a2).sub (a3.mul_left 2)).div_const (t ^ 2))
      have e : (S.cst + S.cst - 2 * S.cst) / t ^ 2 = 0 := by ring
      rw [e] at a4
      refine (a4.congr_fun fun p => ?_).tsum_eq
      simp only [hf]
      rw [S.K.F_sub_comm (t • ζ), show -(t • ζ) - triPoint ℓ p = -(triPoint ℓ p + t • ζ) by abel, S.K.F_neg,
        zero_sub, S.K.F_neg]
      ring
    -- pointwise limits
    have hlim : ∀ p, Tendsto (fun t => f t p) (𝓝[>] 0) (𝓝 (bf (S.K.ddF (triPoint ℓ p)) ζ ζ)) := by
      intro p
      have b1 : ∀ᶠ t : ℝ in 𝓝[>] 0, |f t p - bf (S.K.ddF (triPoint ℓ p)) ζ ζ| ≤ 2 * C3 * ‖ζ‖ ^ 3 * t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : 0 < t := ht
        have c1 := hK (triPoint ℓ p) (t • ζ)
        have c2 := hK (triPoint ℓ p) ((-t) • ζ)
        rw [Ker.dF_smul, bf_smul, norm_smul, Real.norm_eq_abs] at c1 c2
        rw [abs_neg] at c2
        rw [abs_of_pos ht] at c1 c2
        have e1 : (triPoint ℓ p) + (-t) • ζ = triPoint ℓ p - t • ζ := by rw [neg_smul]; abel
        rw [e1] at c2
        have e2 : f t p - bf (S.K.ddF (triPoint ℓ p)) ζ ζ =
            ((S.K.F (triPoint ℓ p + t • ζ) - S.K.F (triPoint ℓ p) - t * S.K.dF (triPoint ℓ p) ζ -
              t ^ 2 * bf (S.K.ddF (triPoint ℓ p)) ζ ζ / 2) +
            (S.K.F (triPoint ℓ p - t • ζ) - S.K.F (triPoint ℓ p) - -t * S.K.dF (triPoint ℓ p) ζ -
              (-t) ^ 2 * bf (S.K.ddF (triPoint ℓ p)) ζ ζ / 2)) / t ^ 2 := by
          simp only [hf]; field_simp; ring
        rw [e2, abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)]
        refine (abs_add_le _ _).trans ?_
        calc _ ≤ C3 * (t * ‖ζ‖) ^ 3 + C3 * (t * ‖ζ‖) ^ 3 := add_le_add c1 c2
          _ = _ := by ring
      have b2 : Tendsto (fun t : ℝ => 2 * C3 * ‖ζ‖ ^ 3 * t) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => 2 * C3 * ‖ζ‖ ^ 3 * t) (𝓝 0) (𝓝 (2 * C3 * ‖ζ‖ ^ 3 * 0)) :=
          tendsto_id.const_mul _
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) b1 b2)
    -- domination
    have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p : ℤ × ℤ, ‖f t p‖ ≤
        B * dcy n (triPoint ℓ p) + (if p = 0 then |bf (S.K.ddF (triPoint ℓ p)) ζ ζ| +
          2 * C3 * ‖ζ‖ ^ 3 else 0) := by
      have ht1 : (0 : ℝ) < min 1 (ℓ / 4 / (‖ζ‖ + 1)) := lt_min one_pos (by positivity)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds ht1)] with t ht htl p
      have ht : 0 < t := ht
      have htl : t ≤ min 1 (ℓ / 4 / (‖ζ‖ + 1)) := htl
      have ht2 : t ≤ 1 := le_trans htl (min_le_left _ _)
      have ht3 : t * ‖ζ‖ ≤ ℓ / 4 := by
        have := le_trans htl (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith [norm_nonneg ζ]
      have hs : ‖t • ζ‖ = t * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      have hs1 : ‖(-t) • ζ‖ = t * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
      have e1 : (triPoint ℓ p) + (-t) • ζ = triPoint ℓ p - t • ζ := by rw [neg_smul]; abel
      by_cases hp : p = 0
      · rw [ite_eq_left hp]
        have c1 := hK (triPoint ℓ p) (t • ζ)
        have c2 := hK (triPoint ℓ p) ((-t) • ζ)
        rw [Ker.dF_smul, bf_smul, hs] at c1
        rw [Ker.dF_smul, bf_smul, hs1, e1] at c2
        have e2 : f t p = bf (S.K.ddF (triPoint ℓ p)) ζ ζ +
            ((S.K.F (triPoint ℓ p + t • ζ) - S.K.F (triPoint ℓ p) - t * S.K.dF (triPoint ℓ p) ζ -
              t ^ 2 * bf (S.K.ddF (triPoint ℓ p)) ζ ζ / 2) +
            (S.K.F (triPoint ℓ p - t • ζ) - S.K.F (triPoint ℓ p) - -t * S.K.dF (triPoint ℓ p) ζ -
              (-t) ^ 2 * bf (S.K.ddF (triPoint ℓ p)) ζ ζ / 2)) / t ^ 2 := by
          simp only [hf]; field_simp; ring
        rw [e2]
        have c3 : ∀ X Y : ℝ, |X| ≤ C3 * (t * ‖ζ‖) ^ 3 → |Y| ≤ C3 * (t * ‖ζ‖) ^ 3 →
            |(X + Y) / t ^ 2| ≤ 2 * C3 * ‖ζ‖ ^ 3 := fun X Y hX hY => by
          rw [abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)]
          refine (abs_add_le _ _).trans ((add_le_add hX hY).trans ?_)
          have : C3 * (t * ‖ζ‖) ^ 3 + C3 * (t * ‖ζ‖) ^ 3 = 2 * C3 * ‖ζ‖ ^ 3 * t ^ 2 * t := by ring
          rw [this]
          exact mul_le_of_le_one_right (by positivity) ht2
        refine (norm_add_le _ _).trans ?_
        have c4 := c3 _ _ c1 c2
        have c5 : 0 ≤ B * dcy n (triPoint ℓ p) := mul_nonneg hB0 (dcy_pos _ _).le
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        linarith
      · rw [ite_eq_right hp, add_zero]
        have hv := norm_triPoint_pos hℓ hp
        have hd := dcy_pos n (triPoint ℓ p)
        have c1 := hV (triPoint ℓ p) (t • ζ) hv (by rw [hs]; exact ht3)
        have c2 := hV (triPoint ℓ p) ((-t) • ζ) hv (by rw [hs1]; exact ht3)
        have c3 := h p (t • ζ) hp (by rw [hs]; exact ht3)
        have c4 := h p ((-t) • ζ) hp (by rw [hs1]; exact ht3)
        have c5 := S.w_nonneg (add_ne_zero' hℓ hv (by rw [hs]; exact ht3 : ‖t • ζ‖ ≤ ℓ / 4))
        have c6 := S.w_nonneg (add_ne_zero' hℓ hv (by rw [hs1]; exact ht3 : ‖(-t) • ζ‖ ≤ ℓ / 4))
        rw [LV_smul, bf_smul, hs] at c1
        rw [LV_smul, bf_smul, hs1] at c2
        rw [hs] at c3
        rw [hs1] at c4
        have c7 := bf_le (hH (triPoint ℓ p) hv) ζ
        have c8 : C * Real.exp (-c * ‖triPoint ℓ p‖ ^ 2) * (t * ‖ζ‖) ^ 2 ≤
            C * D * ‖ζ‖ ^ 2 * dcy n (triPoint ℓ p) * t ^ 2 := by
          have := mul_le_mul_of_nonneg_left (h1 (triPoint ℓ p)) (by positivity : 0 ≤ C * (t * ‖ζ‖) ^ 2)
          calc _ = C * (t * ‖ζ‖) ^ 2 * Real.exp (-c * ‖triPoint ℓ p‖ ^ 2) := by ring
            _ ≤ _ := this
            _ = _ := by ring
        have c9 : C1 * dcy n (triPoint ℓ p) * (t * ‖ζ‖) ^ 3 ≤
            C1 * ‖ζ‖ ^ 3 * dcy n (triPoint ℓ p) * t ^ 2 := by
          have : C1 * dcy n (triPoint ℓ p) * (t * ‖ζ‖) ^ 3 =
            C1 * ‖ζ‖ ^ 3 * dcy n (triPoint ℓ p) * t ^ 2 * t := by ring
          rw [this]; exact mul_le_of_le_one_right (by positivity) ht2
        have w0 := S.w_lattice hp
        have E1 := S.V_eq_add (triPoint ℓ p + t • ζ)
        have E2 := S.V_eq_add (triPoint ℓ p + (-t) • ζ)
        have E3 := S.V_eq_add (triPoint ℓ p)
        rw [w0, add_zero] at E3
        rw [E1, E3] at c1
        rw [E2, E3] at c2
        have e3 : f t p = (S.K.F (triPoint ℓ p + t • ζ) + S.K.F (triPoint ℓ p + (-t) • ζ) -
            2 * S.K.F (triPoint ℓ p)) / t ^ 2 := by simp only [hf]; rw [e1]
        rw [e3, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2),
          div_le_iff₀ (by positivity)]
        have c10 : t ^ 2 * |bf (HV m n (triPoint ℓ p)) ζ ζ| ≤
            t ^ 2 * (4 * (C2 * dcy n (triPoint ℓ p)) * ‖ζ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left c7 (sq_nonneg t)
        have c11 : |t ^ 2 * bf (HV m n (triPoint ℓ p)) ζ ζ| = t ^ 2 * |bf (HV m n (triPoint ℓ p)) ζ ζ| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        have c12 := abs_le.mp (le_of_eq c11)
        have c13 : (-t) ^ 2 = t ^ 2 := by ring
        rw [c13] at c2
        have e4 : B * dcy n (triPoint ℓ p) * t ^ 2 = 2 * (C1 * ‖ζ‖ ^ 3 * dcy n (triPoint ℓ p) * t ^ 2) +
            t ^ 2 * (4 * (C2 * dcy n (triPoint ℓ p)) * ‖ζ‖ ^ 2) +
            2 * (C * D * ‖ζ‖ ^ 2 * dcy n (triPoint ℓ p) * t ^ 2) := by rw [hB]; ring
        rw [e4, abs_le]
        have d1 := abs_le.mp c1
        have d2 := abs_le.mp c2
        constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, c12.1, c12.2]
    have hsum : Summable fun p : ℤ × ℤ => B * dcy n (triPoint ℓ p) +
        (if p = 0 then |bf (S.K.ddF (triPoint ℓ p)) ζ ζ| + 2 * C3 * ‖ζ‖ ^ 3 else 0) := by
      refine ((summable_dcy_zero hℓ hn).mul_left B).add ?_
      exact summable_of_ne_finset_zero (s := {0}) fun p hp =>
        ite_eq_right (by simpa using hp)
    have hT := tendsto_tsum_of_dominated_convergence hsum hlim hdom
    simp only [h0] at hT
    exact (tendsto_nhds_unique hT tendsto_const_nhds)
  -- polarization
  have hs := S.summable_ddF hn hm hℓ
  have hsym : ∀ p, S.K.ddF (triPoint ℓ p) 1 0 = S.K.ddF (triPoint ℓ p) 0 1 := fun p =>
    congrFun (congrFun (S.K.ddF_symm (triPoint ℓ p)) 0) 1
  have k0 := key !₂[1, 0]
  have k1 := key !₂[0, 1]
  have k2 := key !₂[1, 1]
  simp only [bf_eq, hsym, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    zero_mul, one_mul, add_zero, zero_add] at k0 k1 k2
  rw [((hs 0 0).add (hs 0 1)).add (hs 0 1) |>.tsum_add (hs 1 1),
    ((hs 0 0).add (hs 0 1)).tsum_add (hs 0 1), (hs 0 0).tsum_add (hs 0 1), k0, k1] at k2
  have k3 : ∑' p : ℤ × ℤ, S.K.ddF (triPoint ℓ p) 0 1 = 0 := by linarith
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hsym]
  · exact k0
  · exact k3
  · exact k3
  · exact k1

end

end SPair

end LJ.Low
