import LJExp.Deform
import LJExp.LatSum

/-!
# The second variation of the Boltzmann factor

For the deformations `T_± x = x ± λ_R(x) v` with Jacobians `J_±`,
`2 w(x) ≤ J_+ w(T_+ x) + J_- w(T_- x) + w(x) D(ξ ∪ x)`, where `w` is the Boltzmann factor and `D` is
`C R⁻² ∑_a b_R(a) (1 + ∑_{y ≠ a} (|a - y|^{-m} + |a - y|^{-n}))`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ}

section var

variable {K R CV : ℝ} (hK : 0 < K)
  (hlip : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s - t|)
  (hR : 0 < R) {v : Plane} (hv : 10 * K * ‖v‖ ≤ R) (hCV : 0 < CV)
  (hsec : ∀ z δ : Plane, z ≠ 0 → ‖δ‖ ≤ ‖z‖ / 2 →
    Gen.V m n ‖z + δ‖ + Gen.V m n ‖z - δ‖ - 2 * Gen.V m n ‖z‖ ≤
      CV * (‖δ‖ ^ 2 * (‖z‖ ^ 2)⁻¹) * psi m n ‖z‖)

/-- The constant in the variation of a pair. -/
noncomputable def c1 (CV K R : ℝ) (v : Plane) : ℝ := CV * (8 * (K / R) ^ 2 * ‖v‖ ^ 2)

/-- The second variation of a pair. -/
noncomputable def sdv (m n R : ℝ) (v a b : Plane) : ℝ :=
  Gen.V m n (dist (df R v a) (df R v b)) + Gen.V m n (dist (df R (-v) a) (df R (-v) b)) -
    2 * Gen.V m n (dist a b)

include hCV in
lemma c1_nonneg : 0 ≤ c1 CV K R v := by unfold c1; positivity

include hK hlip hR hv hCV hsec in
lemma sdv_le {a b : Plane} (hab : a ≠ b) :
    sdv m n R v a b ≤ c1 CV K R v * (bb R a + bb R b) * psi m n (dist a b) := by
  have hz : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hz0 : 0 < ‖a - b‖ := norm_pos_iff.mpr hz
  set δ := (lam R a - lam R b) • v with hδ
  have h1 := hsec (a - b) δ hz (smul_lam_le hK hlip hR hv a b)
  have e1 : dist (df R v a) (df R v b) = ‖a - b + δ‖ := by rw [dist_eq_norm, df_sub]
  have e2 : dist (df R (-v) a) (df R (-v) b) = ‖a - b - δ‖ := by
    rw [dist_eq_norm, df_sub, smul_neg, ← sub_eq_add_neg]
  unfold sdv
  rw [e1, e2, dist_eq_norm]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (psi_nonneg m n hz0.le))
  have h2 : ‖δ‖ ^ 2 * (‖a - b‖ ^ 2)⁻¹ ≤ 8 * (K / R) ^ 2 * ‖v‖ ^ 2 * (bb R a + bb R b) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), hδ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 := mul_le_mul_of_nonneg_right (lam_sq hK hlip hR a b) (sq_nonneg ‖v‖)
    linarith
  calc CV * (‖δ‖ ^ 2 * (‖a - b‖ ^ 2)⁻¹) ≤ CV * (8 * (K / R) ^ 2 * ‖v‖ ^ 2 * (bb R a + bb R b)) :=
        mul_le_mul_of_nonneg_left h2 hCV.le
    _ = _ := by unfold c1; ring

include hK hlip hR hv hCV hsec in
/-- The variation of the inner energy. -/
lemma energy_var {N : ℕ} {x : Fin N → Plane} (hxi : Function.Injective x) :
    Gen.energy m n (fun i => df R v (x i)) + Gen.energy m n (fun i => df R (-v) (x i)) -
      2 * Gen.energy m n x ≤
    ∑ i, c1 CV K R v * bb R (x i) * ∑ j, if i = j then 0 else psi m n (dist (x i) (x j)) := by
  classical
  have h1 := Gen.sum_offdiag_eq_two_energy (m := m) (n := n) (fun i => df R v (x i))
  have h2 := Gen.sum_offdiag_eq_two_energy (m := m) (n := n) (fun i => df R (-v) (x i))
  have h3 := Gen.sum_offdiag_eq_two_energy (m := m) (n := n) x
  set c := c1 CV K R v with hc
  set S : ℝ := ∑ i, ∑ j, c * bb R (x i) * if i = j then 0 else psi m n (dist (x i) (x j)) with hS
  have hswap : ∑ i, ∑ j, c * bb R (x j) * (if i = j then 0 else psi m n (dist (x i) (x j))) = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [eq_comm (a := j) (b := i), dist_comm (x j) (x i)]
  have h4 : ∑ i, ∑ j, ((if i = j then (0 : ℝ) else Gen.V m n (dist (df R v (x i)) (df R v (x j)))) +
      (if i = j then (0 : ℝ) else Gen.V m n (dist (df R (-v) (x i)) (df R (-v) (x j)))) -
      2 * (if i = j then (0 : ℝ) else Gen.V m n (dist (x i) (x j)))) ≤
      ∑ i, ∑ j, (c * bb R (x i) * (if i = j then 0 else psi m n (dist (x i) (x j))) +
        c * bb R (x j) * (if i = j then 0 else psi m n (dist (x i) (x j)))) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [if_neg hij]
      have := sdv_le hK hlip hR hv hCV hsec fun e => hij (hxi e)
      unfold sdv at this
      linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  rw [h1, h2, h3] at h4
  have e1 : ∑ i, c * bb R (x i) * ∑ j, (if i = j then 0 else psi m n (dist (x i) (x j))) = S := by
    rw [hS]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have e2 : ∑ i, ∑ j, c * bb R (x j) * (if i = j then 0 else psi m n (dist (x i) (x j))) = S := hswap
  rw [e1] at h4 ⊢
  rw [e2] at h4
  linarith

include hK hlip hR hv hCV hsec in
/-- The variation of the interaction with the exterior. -/
lemma outer_var (hn : 2 < n) (hm : n < m) {ξ : Config} (hξ : ∀ a, nb n ξ a ≠ ⊤)
    (hsupp : ∀ y ∈ ξ.1, 2 * R < lg y) {a : Plane} (ha : a ∉ ξ.1) :
    ENNReal.ofReal (wx m n ξ (df R v a) + wx m n ξ (df R (-v) a) - 2 * wx m n ξ a) ≤
      ENNReal.ofReal (c1 CV K R v) * (ENNReal.ofReal (bb R a) *
        ∫⁻ y, ENNReal.ofReal (psi m n (dist a y)) ∂ξ.meas) := by
  have hc := c1_nonneg (K := K) (R := R) (v := v) hCV
  have hb := bb_nonneg R a
  have hs : ∀ u, Summable fun y : ξ.1 => Gen.V m n (dist u y.1) := fun u =>
    (summable_iff hn hm ξ u).mpr (hξ u)
  have hfix : ∀ (w : Plane) (y : ξ.1), df R w y.1 = y.1 := by
    intro w y
    unfold df
    rw [lam_eq_zero hR (hsupp y.1 y.2).le, zero_smul, add_zero]
  have hbz : ∀ y : ξ.1, bb R y.1 = 0 := fun y => by
    unfold bb; rw [if_neg (not_le.mpr (hsupp y.1 y.2))]
  have hterm : ∀ y : ξ.1, Gen.V m n (dist (df R v a) y.1) + Gen.V m n (dist (df R (-v) a) y.1) -
      2 * Gen.V m n (dist a y.1) ≤ c1 CV K R v * bb R a * psi m n (dist a y.1) := by
    intro y
    have h := sdv_le hK hlip hR hv hCV hsec (a := a) (b := y.1) fun e => ha (e ▸ y.2)
    unfold sdv at h
    rwa [hfix, hfix, hbz, add_zero] at h
  have hsum : wx m n ξ (df R v a) + wx m n ξ (df R (-v) a) - 2 * wx m n ξ a =
      ∑' y : ξ.1, (Gen.V m n (dist (df R v a) y.1) + Gen.V m n (dist (df R (-v) a) y.1) -
        2 * Gen.V m n (dist a y.1)) := by
    unfold wx
    rw [((hs _).add (hs _)).tsum_sub ((hs a).mul_left 2), (hs _).tsum_add (hs _), tsum_mul_left]
  have hS := ((hs (df R v a)).add (hs (df R (-v) a))).sub ((hs a).mul_left 2)
  rw [hsum]
  have hψ : ∀ y : ξ.1, 0 ≤ psi m n (dist a y.1) := fun y => psi_nonneg m n dist_nonneg
  rcases hb.eq_or_lt with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · refine tsum_nonpos fun y => (hterm y).trans (le_of_eq ?_)
      rw [← h0, mul_zero, zero_mul]
  · rw [ξ.lintegral_meas]
    by_cases hI : ∑' y : ξ.1, ENNReal.ofReal (psi m n (dist a y.1)) = ⊤
    · rcases hc.eq_or_lt with hc0 | hc0
      · rw [ENNReal.ofReal_of_nonpos]
        · exact zero_le
        · refine tsum_nonpos fun y => (hterm y).trans (le_of_eq ?_)
          rw [← hc0, zero_mul, zero_mul]
      · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h0).ne',
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0).ne']
        exact le_top
    · have hψs : Summable fun y : ξ.1 => psi m n (dist a y.1) :=
        (ENNReal.summable_toReal hI).congr fun y => ENNReal.toReal_ofReal (hψ y)
      have h1 := hS.tsum_le_tsum hterm (hψs.mul_left (c1 CV K R v * bb R a))
      refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
      rw [tsum_mul_left, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc,
        ENNReal.ofReal_tsum_of_nonneg hψ hψs, mul_assoc]

lemma exp_two_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) : Real.exp (-(2 * t)) ≤ 1 - t := by
  have h2 := Real.add_one_le_exp (2 * t)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

include hK hlip hR hv in
/-- The product of the Jacobians. -/
lemma jac_prod {N : ℕ} (x : Fin N → Plane) :
    Real.exp (-(48 * (K / R) ^ 2 * ‖v‖ ^ 2 * ∑ i, bb R (x i))) ≤
      (∏ i, jac R v (x i)) * ∏ i, jac R (-v) (x i) := by
  rw [← Finset.prod_mul_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  set t := (fderiv ℝ (lam R) (x i) v) ^ 2 with ht
  have h1 : jac R v (x i) * jac R (-v) (x i) = 1 - t := by
    unfold jac; rw [map_neg, ht]; ring
  have h2 : t ≤ 1 / 4 := fderiv_app_sq hK hlip hR hv (x i)
  have h3 : t ≤ 24 * (K / R) ^ 2 * bb R (x i) * ‖v‖ ^ 2 := by
    have h4 : t ≤ ‖fderiv ℝ (lam R) (x i)‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [ht, ← mul_pow, ← sq_abs (fderiv ℝ (lam R) (x i) v), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ (lam R) (x i)).le_opNorm v) 2
    exact h4.trans (mul_le_mul_of_nonneg_right (fderiv_lam_sq hK hlip hR (x i)) (sq_nonneg _))
  rw [h1]
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_two_le (sq_nonneg _) h2)
  linarith

/-- The arithmetic and the geometric mean. -/
lemma amgm {w A B δ : ℝ} (hw : 0 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : w ^ 2 * Real.exp (-δ) ≤ A * B) : 2 * w ≤ A + B + w * δ := by
  have h1 : (w * Real.exp (-δ / 2)) ^ 2 = w ^ 2 * Real.exp (-δ) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h2 : (2 * (w * Real.exp (-δ / 2))) ^ 2 ≤ (A + B) ^ 2 := by
    rw [mul_pow, h1]; nlinarith [sq_nonneg (A - B)]
  have h3 := (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).mp h2
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ / 2)) hw
  linarith

/-- The constant in the pointwise inequality. -/
noncomputable def c2 (β CV K R : ℝ) (v : Plane) : ℝ :=
  β * c1 CV K R v + 48 * (K / R) ^ 2 * ‖v‖ ^ 2

include hK hlip hR hv hCV hsec in
/-- The pointwise inequality. -/
theorem variation (hn : 2 < n) (hm : n < m) (hβ : 0 < β) {L : ℕ} (hL : ∀ y ∉ box L, 2 * R < lg y)
    {S : Config} (hS : ∀ a, nb n (S.out (box L)) a ≠ ⊤) {N : ℕ} {x : Fin N → Plane}
    (hxi : Function.Injective x) (hx : ∀ i, x i ∈ box L) :
    2 * gWeight m n β μ (S.out (box L)) x ≤
      ENNReal.ofReal (∏ i, jac R v (x i)) * gWeight m n β μ (S.out (box L)) (fun i => df R v (x i)) +
      ENNReal.ofReal (∏ i, jac R (-v) (x i)) *
        gWeight m n β μ (S.out (box L)) (fun i => df R (-v) (x i)) +
      gWeight m n β μ (S.out (box L)) x * Dd m n R (c2 β CV K R v) ((S.out (box L)).add x) := by
  classical
  set ξ := S.out (box L) with hξdef
  have hv' : 10 * K * ‖-v‖ ≤ R := by rwa [norm_neg]
  have hsupp : ∀ y ∈ ξ.1, 2 * R < lg y := fun y hy => hL y hy.2
  have hxξ : ∀ i, x i ∉ ξ.1 := fun i h => h.2 (hx i)
  have hc := c1_nonneg (K := K) (R := R) (v := v) hCV
  have hc2 : 0 ≤ c2 β CV K R v := by unfold c2; positivity
  set D := Dd m n R (c2 β CV K R v) (ξ.add x) with hD
  set H₀ := ham m n μ ξ x with hH₀
  set H₁ := ham m n μ ξ (fun i => df R v (x i)) with hH₁
  set H₂ := ham m n μ ξ (fun i => df R (-v) (x i)) with hH₂
  set P₁ := ∏ i, jac R v (x i) with hP₁
  set P₂ := ∏ i, jac R (-v) (x i) with hP₂
  have hP₁0 : 0 < P₁ := Finset.prod_pos fun i _ => jac_pos hK hlip hR hv (x i)
  have hP₂0 : 0 < P₂ := Finset.prod_pos fun i _ => jac_pos hK hlip hR hv' (x i)
  rw [gWeight_eq hn hm hS, gWeight_eq hn hm hS, gWeight_eq hn hm hS]
  -- the variation of the exponent
  set I : Fin N → ℝ≥0∞ := fun i => ∫⁻ y, ENNReal.ofReal (psi m n (dist (x i) y)) ∂ξ.meas with hI
  set J : Fin N → ℝ := fun i => ∑ j, if i = j then 0 else psi m n (dist (x i) (x j)) with hJ
  have hψ0 : ∀ i j : Fin N, 0 ≤ if i = j then (0 : ℝ) else psi m n (dist (x i) (x j)) := by
    intro i j; split_ifs
    · exact le_rfl
    · exact psi_nonneg m n dist_nonneg
  have hJ0 : ∀ i, 0 ≤ J i := fun i => Finset.sum_nonneg fun j _ => hψ0 i j
  have hPh : ∀ i, Ph m n (ξ.add x) (x i) = ENNReal.ofReal (J i) + I i := by
    intro i
    unfold Ph
    rw [(ξ.add x).lintegral_split (measurableSet_box L),
      show (ξ.add x).out (box L) = ξ from Config.out_add hx]
    congr 1
    · rw [hξdef, S.setLIntegral_add (measurableSet_box L) hxi hx, hJ,
        ENNReal.ofReal_sum_of_nonneg fun j _ => hψ0 i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg fun h => hij (hxi h).symm]
    · rw [ξ.lintegral_meas, hI]
      dsimp only
      rw [ξ.lintegral_meas]
      refine tsum_congr fun y => ?_
      rw [if_neg fun h : (y : Plane) = x i => hxξ i (h ▸ y.2)]
  have hd : ENNReal.ofReal (H₁ + H₂ - 2 * H₀) ≤
      ENNReal.ofReal (c1 CV K R v) * ∑ i, ENNReal.ofReal (bb R (x i)) * Ph m n (ξ.add x) (x i) := by
    have e : H₁ + H₂ - 2 * H₀ = (Gen.energy m n (fun i => df R v (x i)) +
        Gen.energy m n (fun i => df R (-v) (x i)) - 2 * Gen.energy m n x) +
        ∑ i, (wx m n ξ (df R v (x i)) + wx m n ξ (df R (-v) (x i)) - 2 * wx m n ξ (x i)) := by
      rw [hH₁, hH₂, hH₀]; unfold ham
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have h1 := energy_var hK hlip hR hv hCV hsec hxi
    rw [e]
    refine (ENNReal.ofReal_add_le).trans ?_
    have h2 : ENNReal.ofReal (∑ i, (wx m n ξ (df R v (x i)) + wx m n ξ (df R (-v) (x i)) -
        2 * wx m n ξ (x i))) ≤ ∑ i, ENNReal.ofReal (c1 CV K R v) * (ENNReal.ofReal (bb R (x i)) * I i) :=
      (Finset.le_sum_of_subadditive ENNReal.ofReal (by simp)
        (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun i _ =>
        outer_var hK hlip hR hv hCV hsec hn hm hS hsupp (hxξ i))
    have h3 : ENNReal.ofReal (∑ i, c1 CV K R v * bb R (x i) * J i) =
        ∑ i, ENNReal.ofReal (c1 CV K R v) * (ENNReal.ofReal (bb R (x i)) * ENNReal.ofReal (J i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg (mul_nonneg hc (bb_nonneg R _)) (hJ0 i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (bb_nonneg R _)]
    refine (add_le_add ((ENNReal.ofReal_le_ofReal h1).trans (le_of_eq h3)) h2).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPh i, mul_add, mul_add]
  -- the comparison with `D`
  set δ : ℝ := β * max (H₁ + H₂ - 2 * H₀) 0 + 48 * (K / R) ^ 2 * ‖v‖ ^ 2 * ∑ i, bb R (x i) with hδ
  have hbs : 0 ≤ ∑ i, bb R (x i) := Finset.sum_nonneg fun i _ => bb_nonneg R _
  have hδ0 : 0 ≤ δ := by positivity
  have hδD : ENNReal.ofReal δ ≤ D := by
    set A := ∑ i, ENNReal.ofReal (bb R (x i)) * Ph m n (ξ.add x) (x i) with hA
    set B := ∑ i, ENNReal.ofReal (bb R (x i)) with hB
    have h1 : ENNReal.ofReal (c2 β CV K R v) * (B + A) ≤ D := by
      rw [hD, Dd]
      refine mul_le_mul_right ?_ _
      refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (box L) _)
      rw [hξdef, S.setLIntegral_add (measurableSet_box L) hxi hx, hB, hA, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_add, mul_one]
    refine le_trans ?_ h1
    have e1 : ENNReal.ofReal (∑ i, bb R (x i)) = B :=
      ENNReal.ofReal_sum_of_nonneg fun i _ => bb_nonneg R _
    have e2 : ENNReal.ofReal (max (H₁ + H₂ - 2 * H₀) 0) = ENNReal.ofReal (H₁ + H₂ - 2 * H₀) := by
      rcases le_total (H₁ + H₂ - 2 * H₀) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      · rw [max_eq_left h]
    have hk : 0 ≤ 48 * (K / R) ^ 2 * ‖v‖ ^ 2 := by positivity
    have hbc : 0 ≤ β * c1 CV K R v := by positivity
    rw [hδ, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hβ.le, e2,
      ENNReal.ofReal_mul hk, e1, mul_add, add_comm]
    refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) ?_
    · unfold c2; linarith
    · calc ENNReal.ofReal β * ENNReal.ofReal (H₁ + H₂ - 2 * H₀)
          ≤ ENNReal.ofReal β * (ENNReal.ofReal (c1 CV K R v) * A) := mul_le_mul_right hd _
        _ = ENNReal.ofReal (β * c1 CV K R v) * A := by rw [← mul_assoc, ← ENNReal.ofReal_mul hβ.le]
        _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold c2; linarith)) _
  -- the conclusion
  set w := Real.exp (-β * H₀) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hprod : w ^ 2 * Real.exp (-δ) ≤ P₁ * Real.exp (-β * H₁) * (P₂ * Real.exp (-β * H₂)) := by
    have h1 := jac_prod hK hlip hR hv x
    have h2 : w ^ 2 * Real.exp (-(β * max (H₁ + H₂ - 2 * H₀) 0)) ≤
        Real.exp (-β * H₁) * Real.exp (-β * H₂) := by
      rw [hw, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (le_max_left (H₁ + H₂ - 2 * H₀) 0) hβ.le
      push_cast; linarith
    have e : Real.exp (-δ) = Real.exp (-(β * max (H₁ + H₂ - 2 * H₀) 0)) *
        Real.exp (-(48 * (K / R) ^ 2 * ‖v‖ ^ 2 * ∑ i, bb R (x i))) := by
      rw [← Real.exp_add, hδ]; congr 1; ring
    rw [e, ← mul_assoc]
    calc _ ≤ Real.exp (-β * H₁) * Real.exp (-β * H₂) * (P₁ * P₂) :=
          mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hreal := amgm hw0.le (by positivity) (by positivity) hprod
  have e2 : 2 * ENNReal.ofReal w = ENNReal.ofReal (2 * w) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  refine (le_of_eq e2).trans ((ENNReal.ofReal_le_ofReal hreal).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hP₁0.le,
    ENNReal.ofReal_mul hP₂0.le, ENNReal.ofReal_mul hw0.le]
  exact add_le_add_right (mul_le_mul_right hδD _) _

end var

end LJ.Exp
