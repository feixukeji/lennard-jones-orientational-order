import LJLow.Pair

/-!
# Second order expansions

Hessians of the potential, of a function `Ker.F`, and of `w = V - h` at the lattice points, with cubic
error terms.  At `z ∈ L \ 0` the Hessian `S.Q z` of `w` is nonnegative and decays like a Gaussian, and
`∑_{z ∈ L} ∇²h(z) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LJ.Low

open LJ
open OAI.SharpPlanar (b b_pos)

/-! ### One variable -/

lemma step_bound {g g1 : ℝ → ℝ} {r B : ℝ} {k : ℕ} (hg : ∀ x, |x| ≤ r → HasDerivAt g (g1 x) x)
    (h0 : g 0 = 0) (hB : 0 ≤ B) (h1 : ∀ x, |x| ≤ r → |g1 x| ≤ B * |x| ^ k) {y : ℝ} (hy : |y| ≤ r) :
    |g y| ≤ B * |y| ^ (k + 1) := by
  have h2 := (convex_Icc (-|y|) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g1)
    (C := B * |y| ^ k) (fun x hx => (hg x ((abs_le.mpr hx).trans hy)).hasDerivWithinAt)
    (fun x hx => (h1 x ((abs_le.mpr hx).trans hy)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) k) hB))
    (show (0 : ℝ) ∈ Icc (-|y|) |y| from ⟨by simp, abs_nonneg _⟩)
    (show y ∈ Icc (-|y|) |y| from ⟨neg_abs_le _, le_abs_self _⟩)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  calc |g y| ≤ B * |y| ^ k * |y| := h2
    _ = _ := by ring

lemma taylor3 {g g1 g2 g3 : ℝ → ℝ} {r B : ℝ} (h1 : ∀ x, |x| ≤ r → HasDerivAt g (g1 x) x)
    (h2 : ∀ x, |x| ≤ r → HasDerivAt g1 (g2 x) x) (h3 : ∀ x, |x| ≤ r → HasDerivAt g2 (g3 x) x)
    (e0 : g 0 = 0) (e1 : g1 0 = 0) (e2 : g2 0 = 0) (hB : 0 ≤ B) (hb : ∀ x, |x| ≤ r → |g3 x| ≤ B)
    {y : ℝ} (hy : |y| ≤ r) : |g y| ≤ B * |y| ^ 3 :=
  step_bound (k := 2) h1 e0 hB (fun _ hx => step_bound (k := 1) h2 e1 hB (fun _ hx' =>
    step_bound (k := 0) h3 e2 hB (fun x hx'' => by rw [pow_zero, mul_one]; exact hb x hx'') hx') hx) hy

lemma cos_taylor (a t : ℝ) :
    |Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a| ≤ |t| ^ 3 := by
  have h := taylor3 (g := fun t => Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a)
    (g1 := fun t => -Real.sin (a + t) + Real.sin a + t * Real.cos a)
    (g2 := fun t => -Real.cos (a + t) + Real.cos a) (g3 := fun t => Real.sin (a + t)) (r := |t|) (B := 1)
    (fun x _ => by
      have h1 : HasDerivAt (fun t => a + t) 1 x := (hasDerivAt_id x).const_add a
      refine (((h1.cos.sub_const _).add ((hasDerivAt_id x).mul_const _)).add
        ((((hasDerivAt_id x).pow 2).div_const 2).mul_const _)).congr_deriv ?_
      simp <;> ring)
    (fun x _ => by
      have h1 : HasDerivAt (fun t => a + t) 1 x := (hasDerivAt_id x).const_add a
      refine (((h1.sin.neg).add_const _).add ((hasDerivAt_id x).mul_const _)).congr_deriv ?_
      simp)
    (fun x _ => by
      have h1 : HasDerivAt (fun t => a + t) 1 x := (hasDerivAt_id x).const_add a
      refine ((h1.cos.neg).add_const _).congr_deriv ?_
      simp)
    (by simp) (by simp) (by simp) zero_le_one (fun x _ => Real.abs_sin_le_one _) (y := t) le_rfl
  simpa using h

lemma rpow_taylor {p : ℝ} (hp : 0 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ 3 / 4 →
    |(1 + y) ^ (-p) - 1 + p * y - p * (p + 1) / 2 * y ^ 2| ≤ C * |y| ^ 3 := by
  set C := p * (p + 1) * (p + 2) * (1 / 4 : ℝ) ^ (-p - 3) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun y hy => ?_⟩
  have hd : ∀ (r x : ℝ), |x| ≤ 3 / 4 → HasDerivAt (fun x : ℝ => (1 + x) ^ r) (r * (1 + x) ^ (r - 1)) x :=
    fun r x hx => by
      have h1 : HasDerivAt (fun t => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : 1 + x ≠ 0 := by linarith [(abs_le.mp hx).1]
      have := h1.rpow_const (p := r) (Or.inl h2)
      simpa using this
  refine taylor3 (g := fun y => (1 + y) ^ (-p) - 1 + p * y - p * (p + 1) / 2 * y ^ 2)
    (g1 := fun y => -p * (1 + y) ^ (-p - 1) + p - p * (p + 1) * y)
    (g2 := fun y => p * (p + 1) * (1 + y) ^ (-p - 2) - p * (p + 1))
    (g3 := fun y => -(p * (p + 1) * (p + 2)) * (1 + y) ^ (-p - 3)) (r := 3 / 4)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by simp) (by simp) (by simp) hC0
    (fun x hx => ?_) hy
  · refine ((((hd _ x hx).sub_const 1).add ((hasDerivAt_id x).const_mul p)).sub
      (((hasDerivAt_id x).pow 2).const_mul (p * (p + 1) / 2))).congr_deriv ?_
    simp; ring
  · refine ((((hd _ x hx).const_mul (-p)).add_const p).sub
      ((hasDerivAt_id x).const_mul (p * (p + 1)))).congr_deriv ?_
    rw [show -p - 1 - 1 = -p - 2 by ring]; ring
  · refine (((hd _ x hx).const_mul (p * (p + 1))).sub_const _).congr_deriv ?_
    rw [show -p - 2 - 1 = -p - 3 by ring]; ring
  · have h1 : (1 / 4 : ℝ) ≤ 1 + x := by linarith [(abs_le.mp hx).1]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ p * (p + 1) * (p + 2)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), hC]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith))
      (by positivity)

/-! ### Quadratic forms on the plane -/

/-- The bilinear form of a matrix. -/
def bf (M : Matrix (Fin 2) (Fin 2) ℝ) (ζ η : Plane) : ℝ := ∑ i, ∑ j, ζ i * η j * M i j

lemma bf_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (ζ η : Plane) : bf M ζ η =
    ζ 0 * η 0 * M 0 0 + ζ 0 * η 1 * M 0 1 + ζ 1 * η 0 * M 1 0 + ζ 1 * η 1 * M 1 1 := by
  simp only [bf, Fin.sum_univ_two]; ring

lemma bf_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (ζ : Plane) :
    bf M (t • ζ) (t • ζ) = t ^ 2 * bf M ζ ζ := by
  simp only [bf_eq, PiLp.smul_apply, smul_eq_mul]; ring

lemma bf_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (ζ : Plane) : bf M (-ζ) (-ζ) = bf M ζ ζ := by
  have := bf_smul M (-1) ζ
  simpa using this

lemma bf_sub_mat (M N : Matrix (Fin 2) (Fin 2) ℝ) (ζ η : Plane) :
    bf (M - N) ζ η = bf M ζ η - bf N ζ η := by simp only [bf_eq, Matrix.sub_apply]; ring

lemma inner_two (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

lemma norm_two (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_two]; ring

/-! ### Powers -/

/-- The gradient of `|x|^{-2p}`. -/
noncomputable def pL (p : ℝ) (v ζ : Plane) : ℝ := (‖v‖ ^ 2) ^ (-p) * (-2 * p * (inner ℝ v ζ / ‖v‖ ^ 2))

/-- The Hessian of `|x|^{-2p}`. -/
noncomputable def pH (p : ℝ) (v : Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  (‖v‖ ^ 2) ^ (-p) * (-2 * p * ((if i = j then 1 else 0) / ‖v‖ ^ 2) +
    4 * p * (p + 1) * (v i * v j / (‖v‖ ^ 2) ^ 2))

lemma bf_pH (p : ℝ) (v ζ : Plane) : bf (pH p v) ζ ζ = (‖v‖ ^ 2) ^ (-p) *
    (-2 * p * (‖ζ‖ ^ 2 / ‖v‖ ^ 2) + 4 * p * (p + 1) * (inner ℝ v ζ / ‖v‖ ^ 2) ^ 2) := by
  rw [bf_eq, inner_two, norm_two ζ]
  simp only [pH]
  simp only [ite_true, show ¬ ((0 : Fin 2) = 1) by decide, show ¬ ((1 : Fin 2) = 0) by decide,
    ite_false, zero_div, mul_zero, zero_add]
  ring

lemma pH_symm (p : ℝ) (v : Plane) (i j : Fin 2) : pH p v i j = pH p v j i := by
  unfold pH; rw [mul_comm (v i)]; congr 4; simp only [eq_comm]

lemma pH_neg (p : ℝ) (v : Plane) : pH p (-v) = pH p v := by
  ext i j; unfold pH; rw [norm_neg]; simp

lemma pow_expand {p : ℝ} (hp : 0 < p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ζ : Plane, v ≠ 0 → ‖ζ‖ ≤ ‖v‖ / 4 →
    |(‖v + ζ‖ ^ 2) ^ (-p) - (‖v‖ ^ 2) ^ (-p) - pL p v ζ - bf (pH p v) ζ ζ / 2| ≤
      C * (‖v‖ ^ 2) ^ (-p) * (‖ζ‖ / ‖v‖) ^ 3 := by
  obtain ⟨C, hC, h⟩ := rpow_taylor hp
  refine ⟨C * (9 / 4) ^ 3 + p * (p + 1) / 2 * (17 / 4), by positivity, fun v ζ hv hζ => ?_⟩
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set s := ‖v‖ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  set c := inner ℝ v ζ / s with hc
  set τ := ‖ζ‖ / ‖v‖ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 / 4 := by rw [hτ, div_le_iff₀ hv0]; linarith
  have hcτ : |c| ≤ τ := by
    rw [hc, abs_div, abs_of_pos hs0, hτ, div_le_div_iff₀ hs0 hv0, hs]
    have := abs_real_inner_le_norm v ζ
    nlinarith
  set y := 2 * c + τ ^ 2 with hy
  have hyτ : |y| ≤ 9 / 4 * τ := by
    rw [hy]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg τ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have h1 := h y (by linarith)
  have e1 : ‖v + ζ‖ ^ 2 = s * (1 + y) := by
    rw [norm_add_sq_real, hy, hc, hτ, div_pow, ← hs]; field_simp; ring
  have hy1 : 0 ≤ 1 + y := by linarith [(abs_le.mp hyτ).1]
  have hsp : 0 < s ^ (-p) := Real.rpow_pos_of_pos hs0 _
  have e2 : ‖ζ‖ ^ 2 / s = τ ^ 2 := by rw [hτ, div_pow]
  rw [e1, Real.mul_rpow hs0.le hy1, bf_pH, pL, ← hs, ← hc, e2]
  have e3 : s ^ (-p) * (1 + y) ^ (-p) - s ^ (-p) - s ^ (-p) * (-2 * p * c) -
      s ^ (-p) * (-2 * p * τ ^ 2 + 4 * p * (p + 1) * c ^ 2) / 2 =
      s ^ (-p) * (((1 + y) ^ (-p) - 1 + p * y - p * (p + 1) / 2 * y ^ 2) +
        p * (p + 1) / 2 * (4 * c * τ ^ 2 + τ ^ 4)) := by rw [hy]; ring
  rw [e3, abs_mul, abs_of_pos hsp]
  have h2 : |4 * c * τ ^ 2 + τ ^ 4| ≤ 17 / 4 * τ ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ), abs_of_nonneg (by positivity : 0 ≤ τ ^ 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |c| * τ ^ 2 ≤ τ * τ ^ 2 := mul_le_mul_of_nonneg_right hcτ (sq_nonneg _)
    have h4 : τ * τ ^ 3 ≤ 1 / 4 * τ ^ 3 := mul_le_mul_of_nonneg_right hτ1 (by positivity)
    nlinarith
  have h5 : C * |y| ^ 3 ≤ C * (9 / 4) ^ 3 * τ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hyτ 3) hC
  have h6 : p * (p + 1) / 2 * |4 * c * τ ^ 2 + τ ^ 4| ≤ p * (p + 1) / 2 * (17 / 4 * τ ^ 3) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ ≤ s ^ (-p) * ((C * (9 / 4) ^ 3 + p * (p + 1) / 2 * (17 / 4)) * τ ^ 3) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hsp.le
        rw [abs_mul (p * (p + 1) / 2), abs_of_nonneg (by positivity : 0 ≤ p * (p + 1) / 2)]
        linarith
    _ = _ := by ring

/-! ### The potential -/

/-- The gradient of the potential. -/
noncomputable def LV (m n : ℝ) (v ζ : Plane) : ℝ := (n * pL (m / 2) v ζ - m * pL (n / 2) v ζ) / (m - n)

/-- The Hessian of the potential. -/
noncomputable def HV (m n : ℝ) (v : Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  (n * pH (m / 2) v i j - m * pH (n / 2) v i j) / (m - n)

lemma bf_HV (m n : ℝ) (v ζ : Plane) : bf (HV m n v) ζ ζ =
    (n * bf (pH (m / 2) v) ζ ζ - m * bf (pH (n / 2) v) ζ ζ) / (m - n) := by
  simp only [bf_eq, HV]; ring

lemma HV_neg (m n : ℝ) (v : Plane) : HV m n (-v) = HV m n v := by
  ext i j; unfold HV; rw [pH_neg, pH_neg]

lemma HV_symm (m n : ℝ) (v : Plane) : (HV m n v).transpose = HV m n v := by
  ext i j; rw [Matrix.transpose_apply]; unfold HV; rw [pH_symm, pH_symm (n / 2)]

lemma LV_smul (m n : ℝ) (v ζ : Plane) (t : ℝ) : LV m n v (t • ζ) = t * LV m n v ζ := by
  unfold LV pL; rw [inner_smul_right]; ring

lemma LV_neg_left (m n : ℝ) (v ζ : Plane) : LV m n (-v) ζ = -LV m n v ζ := by
  unfold LV pL; rw [inner_neg_left, norm_neg]; ring

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

lemma V_pow {x : Plane} (hx : x ≠ 0) (m n : ℝ) : Gen.V m n ‖x‖ =
    (n * (‖x‖ ^ 2) ^ (-(m / 2)) - m * (‖x‖ ^ 2) ^ (-(n / 2))) / (m - n) := by
  have h0 := norm_pos_iff.mpr hx
  have h : ∀ k : ℝ, (‖x‖ ^ 2) ^ (-(k / 2)) = ‖x‖ ^ (-k) := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  rw [h, h]; rfl

/-- `|v|^{-k}` is bounded by the decay function away from the origin. -/
lemma pow_le_dcy {k r δ : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hk : r ≤ k) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v : Plane,
    δ ≤ ‖v‖ → ‖v‖ ^ (-k) ≤ D * dcy r v := by
  refine ⟨δ ^ (-(k - r)) * (1 + 1 / δ) ^ r, by positivity, fun v hv => ?_⟩
  have h0 : 0 < ‖v‖ := hδ.trans_le hv
  have e : ‖v‖ ^ (-k) = ‖v‖ ^ (-(k - r)) * ‖v‖ ^ (-r) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have h1 : ‖v‖ ^ (-(k - r)) ≤ δ ^ (-(k - r)) := Real.rpow_le_rpow_of_nonpos hδ hv (by linarith)
  have h2 : ‖v‖ ^ (-r) ≤ (1 + 1 / δ) ^ r * dcy r v := by
    unfold dcy
    rw [Real.rpow_neg h0.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos h0 _),
      ← Real.mul_rpow h0.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hr
    have : 1 ≤ ‖v‖ * (1 / δ) := by rw [mul_one_div, one_le_div hδ]; exact hv
    linarith
  rw [e, mul_assoc]
  exact mul_le_mul h1 h2 (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg hδ.le _)

lemma sq_rpow (x : ℝ) (hx : 0 < x) (p : ℝ) : (x ^ 2) ^ (-p) = x ^ (-(2 * p)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

include hn hm

/-- Second order expansion of the potential. -/
theorem V_taylor {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ζ : Plane, δ ≤ ‖v‖ → ‖ζ‖ ≤ δ / 4 →
    |Gen.V m n ‖v + ζ‖ - Gen.V m n ‖v‖ - LV m n v ζ - bf (HV m n v) ζ ζ / 2| ≤
      C * dcy n v * ‖ζ‖ ^ 3 := by
  have hmn : 0 < m - n := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨C1, hC1, h1⟩ := pow_expand (p := m / 2) (by linarith)
  obtain ⟨C2, hC2, h2⟩ := pow_expand (p := n / 2) (by linarith)
  obtain ⟨D1, hD1, d1⟩ := pow_le_dcy (k := m + 3) (r := n) hδ hn0.le (by linarith)
  obtain ⟨D2, hD2, d2⟩ := pow_le_dcy (k := n + 3) (r := n) hδ hn0.le (by linarith)
  refine ⟨(n * (C1 * D1) + m * (C2 * D2)) / (m - n), by positivity, fun v ζ hv hζ => ?_⟩
  have h0 : 0 < ‖v‖ := hδ.trans_le hv
  have hv0 := norm_pos_iff.mp h0
  have hvz : v + ζ ≠ 0 := by
    intro h
    have h3 : ‖v‖ = ‖ζ‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    linarith
  have hs : ‖ζ‖ ≤ ‖v‖ / 4 := by linarith
  have key : ∀ k : ℝ, (‖v‖ ^ 2) ^ (-(k / 2)) * (‖ζ‖ / ‖v‖) ^ 3 = ‖v‖ ^ (-(k + 3)) * ‖ζ‖ ^ 3 := fun k => by
    rw [sq_rpow _ h0, show -(2 * (k / 2)) = -(k + 3) + (3 : ℕ) by push_cast; ring, Real.rpow_add h0,
      Real.rpow_natCast, div_pow]
    field_simp
  have a1 := h1 v ζ hv0 hs
  have a2 := h2 v ζ hv0 hs
  rw [mul_assoc, key] at a1 a2
  have b1 : C1 * (‖v‖ ^ (-(m + 3)) * ‖ζ‖ ^ 3) ≤ C1 * D1 * (dcy n v * ‖ζ‖ ^ 3) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (d1 v hv) (by positivity)
  have b2 : C2 * (‖v‖ ^ (-(n + 3)) * ‖ζ‖ ^ 3) ≤ C2 * D2 * (dcy n v * ‖ζ‖ ^ 3) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (d2 v hv) (by positivity)
  rw [V_pow hv0, V_pow hvz, bf_HV, LV]
  set X1 := (‖v + ζ‖ ^ 2) ^ (-(m / 2)) - (‖v‖ ^ 2) ^ (-(m / 2)) - pL (m / 2) v ζ -
    bf (pH (m / 2) v) ζ ζ / 2 with hX1
  set X2 := (‖v + ζ‖ ^ 2) ^ (-(n / 2)) - (‖v‖ ^ 2) ^ (-(n / 2)) - pL (n / 2) v ζ -
    bf (pH (n / 2) v) ζ ζ / 2 with hX2
  have e : (n * (‖v + ζ‖ ^ 2) ^ (-(m / 2)) - m * (‖v + ζ‖ ^ 2) ^ (-(n / 2))) / (m - n) -
      (n * (‖v‖ ^ 2) ^ (-(m / 2)) - m * (‖v‖ ^ 2) ^ (-(n / 2))) / (m - n) -
      (n * pL (m / 2) v ζ - m * pL (n / 2) v ζ) / (m - n) -
      (n * bf (pH (m / 2) v) ζ ζ - m * bf (pH (n / 2) v) ζ ζ) / (m - n) / 2 =
      (n * X1 - m * X2) / (m - n) := by rw [hX1, hX2]; ring
  rw [e, abs_div, abs_of_pos hmn, mul_assoc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hmn.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hn0, abs_of_pos hm0]
  have c1 := mul_le_mul_of_nonneg_left (a1.trans b1) hn0.le
  have c2 := mul_le_mul_of_nonneg_left (a2.trans b2) hm0.le
  linarith

/-- Decay of the Hessian. -/
theorem HV_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Plane, δ ≤ ‖v‖ → ∀ i j,
    |HV m n v i j| ≤ C * dcy n v := by
  have hmn : 0 < m - n := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have key : ∀ k : ℝ, n ≤ k → ∃ D : ℝ, 0 ≤ D ∧ ∀ v : Plane, δ ≤ ‖v‖ → ∀ i j,
      |pH (k / 2) v i j| ≤ D * dcy n v := fun k hk => by
    have hk0 : 0 < k := by linarith
    obtain ⟨D, hD, d⟩ := pow_le_dcy (k := k + 2) (r := n) hδ hn0.le (by linarith)
    refine ⟨(k + 2 * k * (k / 2 + 1)) * D, by positivity, fun v hv i j => ?_⟩
    have h0 : 0 < ‖v‖ := hδ.trans_le hv
    have e1 : (‖v‖ ^ 2) ^ (-(k / 2)) / ‖v‖ ^ 2 = ‖v‖ ^ (-(k + 2)) := by
      rw [sq_rpow _ h0, show -(2 * (k / 2)) = -(k + 2) + (2 : ℕ) by push_cast; ring, Real.rpow_add h0,
        Real.rpow_natCast]
      field_simp
    have h1 : ∀ i, |v i| ≤ ‖v‖ := fun i => by
      have := PiLp.norm_apply_le v i
      rwa [Real.norm_eq_abs] at this
    have e2 : pH (k / 2) v i j = ‖v‖ ^ (-(k + 2)) * (-k * (if i = j then 1 else 0) +
        2 * k * (k / 2 + 1) * (v i * v j / ‖v‖ ^ 2)) := by
      rw [← e1]; unfold pH; field_simp; ring
    have h2 : |v i * v j / ‖v‖ ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < ‖v‖ ^ 2), div_le_one (by positivity), pow_two]
      exact mul_le_mul (h1 i) (h1 j) (abs_nonneg _) h0.le
    have h3 : |-k * (if i = j then (1 : ℝ) else 0) + 2 * k * (k / 2 + 1) * (v i * v j / ‖v‖ ^ 2)| ≤
        k + 2 * k * (k / 2 + 1) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_of_pos hk0]
        refine mul_le_of_le_one_right hk0.le ?_
        split_ifs <;> simp
      · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * k * (k / 2 + 1))]
        exact mul_le_of_le_one_right (by positivity) h2
    rw [e2, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact ((mul_comm _ _).trans_le (mul_le_mul h3 (d v hv) (Real.rpow_nonneg h0.le _)
      (by positivity))).trans_eq (by ring)
  obtain ⟨D1, hD1, d1⟩ := key m hm.le
  obtain ⟨D2, hD2, d2⟩ := key n le_rfl
  refine ⟨(n * D1 + m * D2) / (m - n), by positivity, fun v hv i j => ?_⟩
  unfold HV
  rw [abs_div, abs_of_pos hmn, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hmn.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hn0, abs_of_pos hm0]
  have c1 := mul_le_mul_of_nonneg_left (d1 v hv i j) hn0.le
  have c2 := mul_le_mul_of_nonneg_left (d2 v hv i j) hm0.le
  linarith

end

lemma bf_le {M : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (h : ∀ i j, |M i j| ≤ C) (ζ : Plane) :
    |bf M ζ ζ| ≤ 4 * C * ‖ζ‖ ^ 2 := by
  have h1 : ∀ i, |ζ i| ≤ ‖ζ‖ := fun i => by
    have := PiLp.norm_apply_le ζ i
    rwa [Real.norm_eq_abs] at this
  have h2 : ∀ i j, |ζ i * ζ j * M i j| ≤ C * ‖ζ‖ ^ 2 := fun i j => by
    rw [abs_mul, abs_mul, mul_comm C, pow_two]
    exact mul_le_mul (mul_le_mul (h1 i) (h1 j) (abs_nonneg _) (norm_nonneg _)) (h i j) (abs_nonneg _)
      (by positivity)
  unfold bf
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, ζ i * ζ j * M i j| ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, C * ‖ζ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => h2 i j)
    _ = _ := by simp; ring

/-! ### Functions given by a kernel -/

namespace Ker

variable (K : Ker)

lemma integrable_poly {φ : Plane → ℝ} (hφ : Continuous φ) {A : ℝ} {j : ℕ}
    (h : ∀ ξ, |φ ξ| ≤ A * ‖ξ‖ ^ j) : Integrable fun ξ => K.k ξ * φ ξ := by
  have hA : 0 ≤ A := by
    have h1 := h (EuclideanSpace.single 0 1)
    rw [PiLp.norm_single, norm_one, one_pow, mul_one] at h1
    exact (abs_nonneg _).trans h1
  refine K.integrable_mul hφ.aestronglyMeasurable (A := A) (j := j) fun ξ => (h ξ).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ j) hA
  nlinarith [sq_nonneg (‖ξ‖ - 1)]

/-- The gradient. -/
noncomputable def dF (x ζ : Plane) : ℝ :=
  -∫ ξ, K.k ξ * ((2 * π * inner ℝ ζ ξ) * Real.sin (2 * π * inner ℝ x ξ))

/-- The Hessian. -/
noncomputable def ddF (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  -∫ ξ, K.k ξ * ((2 * π) ^ 2 * (ξ i * ξ j) * Real.cos (2 * π * inner ℝ x ξ))

lemma ddF_symm (x : Plane) : (K.ddF x).transpose = K.ddF x := by
  ext i j; simp only [Matrix.transpose_apply, ddF, mul_comm]

lemma ddF_neg (x : Plane) : K.ddF (-x) = K.ddF x := by
  ext i j; simp only [ddF, inner_neg_left, mul_neg, Real.cos_neg]

lemma abs_coord_le (ξ : Plane) (i : Fin 2) : |ξ i| ≤ ‖ξ‖ := by
  have := PiLp.norm_apply_le ξ i
  rwa [Real.norm_eq_abs] at this

lemma integrable_dd (x : Plane) (i j : Fin 2) :
    Integrable fun ξ => K.k ξ * ((2 * π) ^ 2 * (ξ i * ξ j) * Real.cos (2 * π * inner ℝ x ξ)) := by
  refine K.integrable_poly (by fun_prop) (A := (2 * π) ^ 2) (j := 2) fun ξ => ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π) ^ 2)]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pow_two]
  exact mul_le_mul (abs_coord_le ξ i) (abs_coord_le ξ j) (abs_nonneg _) (norm_nonneg _)

lemma bf_ddF (x ζ η : Plane) : bf (K.ddF x) ζ η =
    -∫ ξ, K.k ξ * ((2 * π * inner ℝ ζ ξ) * (2 * π * inner ℝ η ξ) * Real.cos (2 * π * inner ℝ x ξ)) := by
  have e : ∀ ξ : Plane, K.k ξ * ((2 * π * inner ℝ ζ ξ) * (2 * π * inner ℝ η ξ) *
      Real.cos (2 * π * inner ℝ x ξ)) = ∑ i, ∑ j, ζ i * η j *
        (K.k ξ * ((2 * π) ^ 2 * (ξ i * ξ j) * Real.cos (2 * π * inner ℝ x ξ))) := fun ξ => by
    rw [inner_two ζ, inner_two η]; simp only [Fin.sum_univ_two]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (K.integrable_dd x i j).const_mul _, ← Finset.sum_neg_distrib]
  unfold bf
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (K.integrable_dd x i j).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, ddF]; ring

lemma integrable_d (x ζ : Plane) :
    Integrable fun ξ => K.k ξ * ((2 * π * inner ℝ ζ ξ) * Real.sin (2 * π * inner ℝ x ξ)) := by
  refine K.integrable_poly (by fun_prop) (A := 2 * π * ‖ζ‖) (j := 1) fun ξ => ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), pow_one]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ζ ξ) (by positivity)).trans_eq (by ring)

lemma integrable_dd' (x ζ η : Plane) : Integrable fun ξ => K.k ξ *
    ((2 * π * inner ℝ ζ ξ) * (2 * π * inner ℝ η ξ) * Real.cos (2 * π * inner ℝ x ξ)) := by
  have e : ∀ ξ : Plane, K.k ξ * ((2 * π * inner ℝ ζ ξ) * (2 * π * inner ℝ η ξ) *
      Real.cos (2 * π * inner ℝ x ξ)) = ∑ i, ∑ j, ζ i * η j *
        (K.k ξ * ((2 * π) ^ 2 * (ξ i * ξ j) * Real.cos (2 * π * inner ℝ x ξ))) := fun ξ => by
    rw [inner_two ζ, inner_two η]; simp only [Fin.sum_univ_two]; ring
  simp_rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (K.integrable_dd x i j).const_mul _

lemma dF_smul (x ζ : Plane) (t : ℝ) : K.dF x (t • ζ) = t * K.dF x ζ := by
  unfold dF
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inner_smul_left]; simp; ring

lemma dF_neg_left (x ζ : Plane) : K.dF (-x) ζ = -K.dF x ζ := by
  unfold dF
  have h := integral_neg (μ := volume) (fun ξ : Plane =>
    K.k ξ * ((2 * π * inner ℝ ζ ξ) * Real.sin (2 * π * inner ℝ x ξ)))
  rw [← h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inner_neg_left, mul_neg, Real.sin_neg]; ring

/-- Second order expansion with a uniform constant. -/
theorem taylor : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ζ : Plane,
    |K.F (x + ζ) - K.F x - K.dF x ζ - bf (K.ddF x) ζ ζ / 2| ≤ C * ‖ζ‖ ^ 3 := by
  have i3 : Integrable fun ξ => |K.k ξ| * ((2 * π) ^ 3 * ‖ξ‖ ^ 3) := by
    have h := K.integrable_poly (φ := fun ξ => (2 * π) ^ 3 * ‖ξ‖ ^ 3) (by fun_prop) (A := (2 * π) ^ 3)
      (j := 3) fun ξ => by rw [abs_of_nonneg (by positivity)]
    refine h.abs.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * π) ^ 3 * ‖ξ‖ ^ 3)]
  refine ⟨∫ ξ, |K.k ξ| * ((2 * π) ^ 3 * ‖ξ‖ ^ 3), integral_nonneg fun ξ => by positivity,
    fun x ζ => ?_⟩
  have e : K.F (x + ζ) - K.F x - K.dF x ζ - bf (K.ddF x) ζ ζ / 2 =
      ∫ ξ, K.k ξ * (Real.cos (2 * π * inner ℝ x ξ + 2 * π * inner ℝ ζ ξ) - Real.cos (2 * π * inner ℝ x ξ) +
        (2 * π * inner ℝ ζ ξ) * Real.sin (2 * π * inner ℝ x ξ) +
        (2 * π * inner ℝ ζ ξ) ^ 2 / 2 * Real.cos (2 * π * inner ℝ x ξ)) := by
    have e1 : ∀ ξ : Plane, K.k ξ * (Real.cos (2 * π * inner ℝ x ξ + 2 * π * inner ℝ ζ ξ) -
        Real.cos (2 * π * inner ℝ x ξ) + (2 * π * inner ℝ ζ ξ) * Real.sin (2 * π * inner ℝ x ξ) +
        (2 * π * inner ℝ ζ ξ) ^ 2 / 2 * Real.cos (2 * π * inner ℝ x ξ)) =
        K.k ξ * Real.cos (2 * π * inner ℝ (x + ζ) ξ) - K.k ξ * Real.cos (2 * π * inner ℝ x ξ) +
        K.k ξ * ((2 * π * inner ℝ ζ ξ) * Real.sin (2 * π * inner ℝ x ξ)) +
        1 / 2 * (K.k ξ * ((2 * π * inner ℝ ζ ξ) * (2 * π * inner ℝ ζ ξ) *
          Real.cos (2 * π * inner ℝ x ξ))) := fun ξ => by
      rw [inner_add_left, mul_add]; ring
    simp_rw [e1]
    have a1 : Integrable fun ξ => K.k ξ * Real.cos (2 * π * inner ℝ (x + ζ) ξ) -
        K.k ξ * Real.cos (2 * π * inner ℝ x ξ) := (K.integrable_cos _).sub (K.integrable_cos _)
    have a2 : Integrable fun ξ => K.k ξ * Real.cos (2 * π * inner ℝ (x + ζ) ξ) -
        K.k ξ * Real.cos (2 * π * inner ℝ x ξ) +
        K.k ξ * ((2 * π * inner ℝ ζ ξ) * Real.sin (2 * π * inner ℝ x ξ)) := a1.add (K.integrable_d x ζ)
    rw [integral_add a2 ((K.integrable_dd' x ζ ζ).const_mul _), integral_add a1 (K.integrable_d x ζ),
      integral_sub (K.integrable_cos _) (K.integrable_cos _), integral_const_mul, bf_ddF]
    unfold F dF; ring
  rw [e, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i3.mul_const _) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((cos_taylor _ _).trans
    (?_ : _ ≤ (2 * π) ^ 3 * (‖ζ‖ * ‖ξ‖) ^ 3)) (abs_nonneg _)).trans_eq (by ring)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ζ ξ) 3)
    (by positivity)

end Ker

end LJ.Low
