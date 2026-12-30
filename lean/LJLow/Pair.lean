import LJLow.Profile
import LJLow.Kernel
import LJLocal.GenBase
import LJLocal.Frozen

/-!
# The sharp pair at spacing `ℓ ≤ a`

`h ≤ V`, with equality on `ℓ A₂ \ 0`, and `ĥ ≥ 0` vanishes on the nonzero vectors of the dual lattice.
For `ℓ = a` also `ĥ(0) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace LJ.Low

open LJ LJ.Gen
open OAI.SharpPlanar (b b_pos b_sq hexNat Node hexNode)

structure SPair (m n ℓ : ℝ) where
  K : Ker
  kpos : ∀ ξ, 0 ≤ K.k ξ
  dual : ∀ ξ, (∃ j : Node, ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 = j.val) → K.k ξ = 0
  le : ∀ x : Plane, x ≠ 0 → K.F x ≤ Gen.V m n ‖x‖
  touch : ∀ p : ℤ × ℤ, p ≠ 0 → K.F (triPoint ℓ p) = Gen.V m n ‖triPoint ℓ p‖
  gap : ∃ C c : ℝ, 0 < c ∧ ∀ x : Plane, ℓ / 2 ≤ ‖x‖ →
    Gen.V m n ‖x‖ - K.F x ≤ C * Real.exp (-c * ‖x‖ ^ 2)
  low : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ x : Plane, x ≠ 0 → ‖x‖ ≤ 9 / 10 * ℓ → w₀ ≤ Gen.V m n ‖x‖ - K.F x
  quad : ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, |‖x‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 →
    c * (‖x‖ ^ 2 / ℓ ^ 2 - 1) ^ 2 ≤ Gen.V m n ‖x‖ - K.F x

/-- The kernel of a profile. -/
noncomputable def Prof.ker {U : ℝ → ℝ} (P : Prof U) {ℓ : ℝ} (hℓ : 0 < ℓ) : Ker where
  k ξ := ℓ ^ 2 * b * P.g (ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2)
  cont := by
    have h : Continuous (𝓕 (fun x : Plane => (IsRad.fn P.f ℓ x : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) (P.rad.integrable_fn hℓ).ofReal
    exact (Complex.continuous_re.comp h).congr fun ξ => by
      simp only [Function.comp_apply]; rw [P.rad.fourier_fn hℓ, Complex.ofReal_re]
  rad ξ η h := by rw [h]
  C := ℓ ^ 2 * b * P.g_decay.choose
  c := P.g_decay.choose_spec.choose * (ℓ ^ 2 * b ^ 2)
  c_pos := by
    have := P.g_decay.choose_spec.choose_spec.1
    have := b_pos
    positivity
  bound ξ := by
    have hb := b_pos
    have h := P.g_decay.choose_spec.choose_spec.2 (ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) (by positivity)
    have h0 := P.g_nonneg (ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) (by positivity)
    rw [abs_of_nonneg (by positivity), mul_assoc (ℓ ^ 2 * b) _ (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity)
    congr 2; ring

lemma Prof.ker_F {U : ℝ → ℝ} (P : Prof U) {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Plane) :
    (P.ker hℓ).F x = P.f (‖x‖ ^ 2 / ℓ ^ 2) := by
  have e : 𝓕 (fun x : Plane => (IsRad.fn P.f ℓ x : ℂ)) = fun ξ => ((P.ker hℓ).k ξ : ℂ) :=
    funext fun ξ => P.rad.fourier_fn hℓ ξ
  have hc : Continuous fun x : Plane => (IsRad.fn P.f ℓ x : ℂ) :=
    Complex.continuous_ofReal.comp (P.rad.continuous_fn hℓ)
  have h1 := hc.fourierInv_fourier_eq (P.rad.integrable_fn hℓ).ofReal (P.rad.integrable_fourier_fn hℓ)
  have h2 := congrFun h1 (-x)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, e, (P.ker hℓ).F_fourier] at h2
  have h3 : (P.ker hℓ).F x = IsRad.fn P.f ℓ (-x) := by exact_mod_cast h2
  rw [h3, IsRad.fn, norm_neg]

/-- A strict profile gives a sharp pair. -/
noncomputable def SPair.ofProf {m n ℓ : ℝ} (hℓ : 0 < ℓ) {U : ℝ → ℝ} (P : Prof U) (hS : P.Strict)
    (hU : ∀ x : Plane, x ≠ 0 → Gen.V m n ‖x‖ = U (‖x‖ ^ 2 / ℓ ^ 2)) : SPair m n ℓ where
  K := P.ker hℓ
  kpos ξ := by
    have hb := b_pos
    have := P.g_nonneg (ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2) (by positivity)
    change 0 ≤ ℓ ^ 2 * b * P.g _
    positivity
  dual ξ h := by
    obtain ⟨j, hj⟩ := h
    change ℓ ^ 2 * b * P.g _ = 0
    rw [hj, P.g_node, mul_zero]
  le x hx := by
    have := norm_pos_iff.mpr hx
    rw [P.ker_F, hU x hx]; exact P.le _ (by positivity)
  touch p hp := by
    have h1 := triPoint_ne_zero hℓ hp
    have h2 : ‖triPoint ℓ p‖ ^ 2 / ℓ ^ 2 = (hexNode p hp).val := by
      rw [norm_triPoint_sq]; field_simp; rfl
    rw [P.ker_F, hU _ h1, h2, P.touch]
  gap := by
    obtain ⟨C, c, hc, h⟩ := P.gap
    refine ⟨C, c / ℓ ^ 2, by positivity, fun x hx => ?_⟩
    have h0 : 0 < ‖x‖ := by linarith
    have h1 : 1 / 4 ≤ ‖x‖ ^ 2 / ℓ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [P.ker_F, hU x (norm_pos_iff.mp h0)]
    refine (h _ h1).trans (le_of_eq ?_)
    congr 2; ring
  low := by
    obtain ⟨w, hw, h⟩ := hS.low
    refine ⟨w, hw, fun x hx hx1 => ?_⟩
    have h0 := norm_pos_iff.mpr hx
    rw [P.ker_F, hU x hx]
    refine h _ (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  quad := by
    obtain ⟨c, hc, h⟩ := hS.quad
    refine ⟨c, hc, fun x hx => ?_⟩
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx; norm_num at hx
    rw [P.ker_F, hU x h0]
    exact h _ hx

section

variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m)

/-- The value of the potential in the variable `s = |x|²/ℓ²`. -/
lemma V_scaled (hℓ : 0 < ℓ) {x : Plane} (hx : x ≠ 0) : Gen.V m n ‖x‖ =
    (n * ℓ ^ (-m) * (‖x‖ ^ 2 / ℓ ^ 2) ^ (-(m / 2)) - m * ℓ ^ (-n) * (‖x‖ ^ 2 / ℓ ^ 2) ^ (-(n / 2))) /
      (m - n) := by
  have h0 := norm_pos_iff.mpr hx
  have h : ∀ k : ℝ, ℓ ^ (-k) * (‖x‖ ^ 2 / ℓ ^ 2) ^ (-(k / 2)) = ‖x‖ ^ (-k) := by
    intro k
    rw [← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(k / 2) = -k by push_cast; ring, Real.div_rpow h0.le hℓ.le]
    have := (Real.rpow_pos_of_pos hℓ (-k)).ne'
    field_simp
  unfold Gen.V
  rw [mul_assoc, mul_assoc, h, h]

include hn hm

/-- The sharp pair at the optimal spacing. -/
theorem exists_spair_opt : ∃ S : SPair m n (spacing m n), S.K.k 0 = 0 := by
  obtain ⟨P, hS, h0⟩ := exists_prof (pair hn hm)
  refine ⟨SPair.ofProf (spacing_pos hn hm) P hS fun x hx =>
    V_eq hn hm (norm_pos_iff.mpr hx), ?_⟩
  change _ * P.g _ = 0
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, h0, mul_zero]

/-- The sharp pair at smaller spacings. -/
theorem exists_spair (hℓ : 0 < ℓ) (hℓa : ℓ ≤ spacing m n) : Nonempty (SPair m n ℓ) := by
  rcases hℓa.eq_or_lt with rfl | hlt
  · exact ⟨(exists_spair_opt hn hm).choose⟩
  have ha := spacing_pos hn hm
  set a := spacing m n with hadef
  obtain ⟨P, hS, -⟩ := exists_prof (pair hn hm)
  obtain ⟨P₁⟩ := exists_pureProf (q := m / 2) (by linarith)
  have hmn : 0 < m - n := by linarith
  set t := ℓ ^ (-n) / a ^ (-n) with ht
  have h1 : 0 < ℓ ^ (-n) := Real.rpow_pos_of_pos hℓ _
  have h2 : 0 < a ^ (-n) := Real.rpow_pos_of_pos ha _
  have h3 : 0 < a ^ (-m) := Real.rpow_pos_of_pos ha _
  have h4 : 0 < ℓ ^ (-m) := Real.rpow_pos_of_pos hℓ _
  have ht0 : 0 < t := div_pos h1 h2
  set β := n * (ℓ ^ (-m) - t * a ^ (-m)) / (m - n) with hβ
  have hβ0 : 0 < β := by
    have h5 : a ^ (-(m - n)) < ℓ ^ (-(m - n)) := Real.rpow_lt_rpow_of_neg hℓ hlt (by linarith)
    have e1 : a ^ (-m) = a ^ (-(m - n)) * a ^ (-n) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have e2 : ℓ ^ (-m) = ℓ ^ (-(m - n)) * ℓ ^ (-n) := by
      rw [← Real.rpow_add hℓ]; congr 1; ring
    have h6 : t * a ^ (-m) < ℓ ^ (-m) := by
      rw [ht, e1, e2, div_mul_eq_mul_div, div_lt_iff₀ h2]
      nlinarith [mul_pos h1 h2, mul_lt_mul_of_pos_right h5 (mul_pos h1 h2)]
    have : 0 < n := by linarith
    have := sub_pos.mpr h6
    positivity
  refine ⟨SPair.ofProf hℓ ((P.smul t ht0).add (P₁.smul β hβ0)) ((hS.smul t ht0).add _) fun x hx => ?_⟩
  rw [V_scaled hℓ hx]
  set s := ‖x‖ ^ 2 / ℓ ^ 2
  unfold PowPair.v pair
  dsimp only
  rw [← hadef, hβ, ht]
  field_simp
  ring

end

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The gap `w = V - h`. -/
noncomputable def w (x : Plane) : ℝ := Gen.V m n ‖x‖ - S.K.F x

lemma w_nonneg {x : Plane} (hx : x ≠ 0) : 0 ≤ S.w x := sub_nonneg.mpr (S.le x hx)

lemma w_lattice {p : ℤ × ℤ} (hp : p ≠ 0) : S.w (triPoint ℓ p) = 0 :=
  sub_eq_zero.mpr (S.touch p hp).symm

lemma w_isometry (A : Plane ≃ₗᵢ[ℝ] Plane) (x : Plane) : S.w (A x) = S.w x := by
  unfold w; rw [A.norm_map, S.K.F_isometry]

lemma w_neg (x : Plane) : S.w (-x) = S.w x := by unfold w; rw [norm_neg, S.K.F_neg]

lemma V_eq_add (x : Plane) : Gen.V m n ‖x‖ = S.K.F x + S.w x := by unfold w; ring

/-- Bound for the potential away from the origin. -/
lemma abs_V_le (hn : 2 < n) (hm : n < m) {δ : ℝ} (hδ : 0 < δ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Plane,
    δ ≤ ‖x‖ → |Gen.V m n ‖x‖| ≤ D * dcy n x := by
  have hmn : 0 < m - n := by linarith
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hδ1 : 0 < δ ^ (-(m - n)) := Real.rpow_pos_of_pos hδ _
  refine ⟨(n * δ ^ (-(m - n)) + m) / (m - n) * (1 + 1 / δ) ^ n, by positivity, fun x hx => ?_⟩
  set r := ‖x‖ with hr
  have h0 : 0 < r := hδ.trans_le hx
  have h1 : r ^ (-m) ≤ δ ^ (-(m - n)) * r ^ (-n) := by
    have e : r ^ (-m) = r ^ (-(m - n)) * r ^ (-n) := by rw [← Real.rpow_add h0]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ hx (by linarith))
      (Real.rpow_pos_of_pos h0 _).le
  have h2 : r ^ (-n) ≤ (1 + 1 / δ) ^ n * dcy n x := by
    unfold dcy
    rw [← hr, Real.rpow_neg h0.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos h0 _),
      ← Real.mul_rpow h0.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hn0.le
    have : 1 ≤ r * (1 / δ) := by rw [mul_one_div, one_le_div hδ]; exact hx
    linarith
  have p1 := (Real.rpow_pos_of_pos h0 (-m)).le
  have p2 := (Real.rpow_pos_of_pos h0 (-n)).le
  unfold Gen.V
  rw [abs_div, abs_of_pos hmn, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hmn.le
  calc |n * r ^ (-m) - m * r ^ (-n)| ≤ n * r ^ (-m) + m * r ^ (-n) := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg hn0.le p1, mul_nonneg hm0.le p2]
    _ ≤ (n * δ ^ (-(m - n)) + m) * r ^ (-n) := by nlinarith
    _ ≤ (n * δ ^ (-(m - n)) + m) * ((1 + 1 / δ) ^ n * dcy n x) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Gaussian decay implies power decay. -/
lemma exp_le_dcy {c : ℝ} (hc : 0 < c) (r : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Plane,
    Real.exp (-c * ‖x‖ ^ 2) ≤ D * dcy r x := by
  obtain ⟨k, hk⟩ := exists_nat_ge r
  obtain ⟨E, hE, h⟩ := exp_le_decay hc k
  refine ⟨E * 2 ^ k, by positivity, fun x => (h _ (sq_nonneg _)).trans ?_⟩
  have h1 : dcy k x ≤ dcy r x := dcy_mono hk x
  have h2 : dcy k x = ((1 + ‖x‖) ^ k)⁻¹ := by
    unfold dcy; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h3 : (1 + ‖x‖) ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have h4 := pow_le_pow_left₀ (by positivity) h3 k
  calc E / (1 + ‖x‖ ^ 2) ^ k ≤ E * 2 ^ k * dcy k x := by
        rw [h2, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc E,
          ← mul_pow]
        exact mul_le_mul_of_nonneg_left h4 hE
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

include S in
/-- Decay of the auxiliary function. -/
theorem decay (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x,
    |S.K.F x| ≤ D * dcy n x := by
  obtain ⟨D1, hD1, h1⟩ := abs_V_le hn hm (half_pos hℓ)
  obtain ⟨C, c, hc, h2⟩ := S.gap
  obtain ⟨D2, hD2, h3⟩ := exp_le_dcy hc n
  set M := ∫ ξ, |S.K.k ξ| with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  refine ⟨D1 + |C| * D2 + M * (1 + ℓ / 2) ^ n, by positivity, fun x => ?_⟩
  have hp := dcy_pos n x
  have hMn : 0 ≤ M * (1 + ℓ / 2) ^ n := by positivity
  by_cases hx : ℓ / 2 ≤ ‖x‖
  · have h4 := h1 x hx
    have h5 := h2 x hx
    have h6 : 0 ≤ Gen.V m n ‖x‖ - S.K.F x := S.w_nonneg (norm_pos_iff.mp (by linarith))
    have h7 : C * Real.exp (-c * ‖x‖ ^ 2) ≤ |C| * D2 * dcy n x := by
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) (h3 x) (Real.exp_pos _).le (abs_nonneg _)
    have h8 := mul_nonneg hMn hp.le
    rw [abs_le] at h4 ⊢
    constructor <;> nlinarith
  · push Not at hx
    have h4 : 1 ≤ (1 + ℓ / 2) ^ n * dcy n x := by
      unfold dcy
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h5 : M ≤ M * (1 + ℓ / 2) ^ n * dcy n x := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hM0 h4
    have h6 : 0 ≤ (D1 + |C| * D2) * dcy n x := by positivity
    have h7 := S.K.abs_F_le x
    rw [add_mul]; linarith

/-- The value of the lattice sum. -/
noncomputable def cst : ℝ := (ℓ ^ 2 * b)⁻¹ * S.K.k 0

lemma cst_nonneg : 0 ≤ S.cst := by
  have := b_pos
  exact mul_nonneg (by positivity) (S.kpos 0)

theorem poisson (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (z : Plane) :
    HasSum (fun p : ℤ × ℤ => S.K.F (z - triPoint ℓ p)) S.cst := by
  obtain ⟨D, -, h⟩ := S.decay hn hm hℓ
  exact S.K.poisson hℓ hn h S.dual z

lemma integrable (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) : Integrable S.K.F := by
  obtain ⟨D, -, h⟩ := S.decay hn hm hℓ
  exact S.K.integrable_F hn h

/-- Lattice sums of `w`. -/
lemma summable_w (hℓ : 0 < ℓ) (z : Plane) :
    Summable fun p : ℤ × ℤ => S.w (z - triPoint ℓ p) := by
  obtain ⟨C, c, hc, h⟩ := S.gap
  obtain ⟨D, hD, h1⟩ := exp_le_dcy hc 3
  have hs := (summable_dcy hℓ (r := 3) (by norm_num) z).mul_left (|C| * D)
  refine Summable.of_norm_bounded_eventually hs ?_
  have hf := (summable_dcy hℓ (r := 3) (by norm_num) z).tendsto_cofinite_zero
  have h2 : 0 < (1 + ℓ / 2) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  filter_upwards [hf.eventually (gt_mem_nhds h2)] with p hp
  have h3 : ℓ / 2 ≤ ‖z - triPoint ℓ p‖ := by
    by_contra hlt
    push Not at hlt
    refine absurd hp (not_lt.mpr ?_)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h4 : z - triPoint ℓ p ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [Real.norm_of_nonneg (S.w_nonneg h4)]
  refine (h _ h3).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (h1 _) (Real.exp_pos _).le (abs_nonneg _)

end SPair

/-- The lattice sum of the potential at spacing `ℓ`. -/
noncomputable def siteSum (m n ℓ : ℝ) : ℝ := ∑' p : NZ, Gen.V m n ‖triPoint ℓ p.1‖

lemma SPair.siteSum_eq {m n ℓ : ℝ} (S : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) :
    siteSum m n ℓ = S.cst - S.K.F 0 := by
  have h := S.poisson hn hm hℓ 0
  have h1 : HasSum (fun p : ℤ × ℤ => S.K.F (triPoint ℓ p)) S.cst := by
    refine h.congr_fun fun p => ?_
    rw [zero_sub, S.K.F_neg]
  have h2 := Local.tsum_split_zero h1.summable
  rw [h1.tsum_eq, triPoint_zero'] at h2
  have h3 : siteSum m n ℓ = ∑' p : NZ, S.K.F (triPoint ℓ p.1) :=
    tsum_congr fun p => (S.touch p.1 p.2).symm
  rw [h3, h2]; ring

end LJ.Low
