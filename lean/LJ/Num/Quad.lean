import LJ.Num.FixSound
import LJCheck.Model
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A quadrature rule with numerically verified moments

A rule whose moments are only approximately exact still integrates analytic functions accurately;
`checkQuad` verifies the moments of the Gauss-Legendre data to precision `2^-390`.
-/

open Complex Metric
open scoped Real

namespace LJCheck

lemma integral_shift_pow (c r : ℝ) (k : ℕ) :
    ∫ t in c - r..c + r, (t - c) ^ k = r ^ (k + 1) * ∫ y in (-1 : ℝ)..1, y ^ k := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ k) c, integral_pow, integral_pow]
  have h1 : c - r - c = -r := by ring
  have h2 : c + r - c = r := by ring
  rw [h1, h2, neg_pow r (k + 1), neg_pow (1 : ℝ) (k + 1), one_pow, mul_one]
  ring

theorem quad_error {f : ℂ → ℂ} {c r R M ε : ℝ} (hr : 0 < r) (hR : r < R)
    (hf : ∀ t ∈ closedBall (c : ℂ) R, DifferentiableAt ℂ f t)
    (hM : ∀ t ∈ closedBall (c : ℂ) R, ‖f t‖ ≤ M) {n D : ℕ} (x w : ℕ → ℝ)
    (hx : ∀ i < n, |x i| ≤ 1)
    (hmom : ∀ k < D, |∑ i ∈ Finset.range n, w i * x i ^ k - ∫ y in (-1 : ℝ)..1, y ^ k| ≤ ε) :
    ‖(∫ t in c - r..c + r, f t) -
        ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ)‖ ≤
      r * M * ((2 + ∑ i ∈ Finset.range n, |w i|) * ((r / R) ^ D / (1 - r / R)) +
        ε * ∑ k ∈ Finset.range D, (r / R) ^ k) := by
  have hR0 : 0 < R := hr.trans hR
  have hq0 : 0 ≤ r / R := (div_pos hr hR0).le
  have hq1 : r / R < 1 := (div_lt_one hR0).mpr hR
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self hR0.le))
  set a : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k f c with ha
  have hdcl : DiffContOnCl ℂ f (ball (c : ℂ) R) := by
    refine ⟨fun t ht => (hf t (ball_subset_closedBall ht)).differentiableWithinAt, ?_⟩
    rw [closure_ball _ hR0.ne']
    exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hak : ∀ k, ‖a k‖ ≤ M / R ^ k := by
    intro k
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0 hdcl
      (fun z hz => hM z (sphere_subset_closedBall hz))
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [ha]
    dsimp only
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ hfac, ← mul_div_assoc]
    exact h
  have hsum : ∀ t : ℝ, |t - c| ≤ r → HasSum (fun k => a k * ((t : ℂ) - c) ^ k) (f t) := by
    intro t ht
    have htb : (t : ℂ) ∈ ball (c : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt ht hR
    have h := Complex.hasSum_taylorSeries_on_ball (f := f) (c := (c : ℂ)) (r := R)
      (fun z hz => (hf z (ball_subset_closedBall hz)).differentiableWithinAt) htb
    refine h.congr_fun fun k => ?_
    rw [ha]
    simp only [smul_eq_mul]
    ring
  set P : ℝ → ℂ := fun t => ∑ k ∈ Finset.range D, a k * ((t : ℂ) - c) ^ k with hP
  set E : ℝ := M * ((r / R) ^ D / (1 - r / R)) with hE
  have htail : ∀ t : ℝ, |t - c| ≤ r → ‖f t - P t‖ ≤ E := by
    intro t ht
    have h := (hasSum_nat_add_iff' D).mpr (hsum t ht)
    have hg : HasSum (fun k => M * (r / R) ^ D * (r / R) ^ k) E := by
      have h' := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * (r / R) ^ D)
      have e : M * (r / R) ^ D * (1 - r / R)⁻¹ = E := by rw [hE]; ring
      rwa [e] at h'
    refine h.norm_le_of_bounded hg fun k => ?_
    have hb : ‖((t : ℂ) - c)‖ ≤ r := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact ht
    rw [norm_mul, norm_pow]
    refine (mul_le_mul (hak (k + D)) (pow_le_pow_left₀ (norm_nonneg _) hb _)
      (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_add, add_comm D k, div_pow]
    ring
  have hfc : ContinuousOn (fun t : ℝ => f t) (Set.uIcc (c - r) (c + r)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have htb : (t : ℂ) ∈ closedBall (c : ℂ) R := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : |t - c| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    exact ((hf _ htb).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => f t) MeasureTheory.volume (c - r) (c + r) :=
    hfc.intervalIntegrable
  -- integral of the remainder
  have h1 : ‖(∫ t in c - r..c + r, f t) - ∫ t in c - r..c + r, P t‖ ≤ E * (2 * r) := by
    rw [← intervalIntegral.integral_sub hint (hPc.intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := E)
      (f := fun t : ℝ => f t - P t) (a := c - r) (b := c + r) (fun t ht => ?_)
    · refine h.trans (le_of_eq ?_)
      rw [show c + r - (c - r) = 2 * r by ring, abs_of_pos (by linarith)]
    · rw [Set.uIoc_of_le (by linarith)] at ht
      exact htail t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- sum of the remainder
  have h2 : ‖(∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ)) -
      ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)‖ ≤
      r * (∑ i ∈ Finset.range n, |w i|) * E := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left (htail _ ?_) (by positivity)
    rw [show c + r * x i - c = r * x i by ring, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hx i (Finset.mem_range.mp hi))
  -- the polynomial part
  have h3 : ‖(∫ t in c - r..c + r, P t) -
      ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)‖ ≤
      r * M * (ε * ∑ k ∈ Finset.range D, (r / R) ^ k) := by
    have eI : (∫ t in c - r..c + r, P t) = ∑ k ∈ Finset.range D,
        a k * ((r ^ (k + 1) * ∫ y in (-1 : ℝ)..1, y ^ k : ℝ) : ℂ) := by
      rw [hP]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, ← integral_shift_pow c r k,
          ← intervalIntegral.integral_ofReal]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        push_cast; ring
      · intro k _
        exact (by fun_prop : Continuous fun t : ℝ => a k * ((t : ℂ) - c) ^ k).intervalIntegrable _ _
    have eS : (∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)) =
        ∑ k ∈ Finset.range D,
          a k * ((r ^ (k + 1) * ∑ i ∈ Finset.range n, w i * x i ^ k : ℝ) : ℂ) := by
      rw [hP]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((c + r * x i : ℝ) : ℂ) - (c : ℂ) = (r : ℂ) * (x i : ℂ) := by push_cast; ring
      rw [e, mul_pow]
      push_cast
      ring
    rw [eI, eS, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_sub, ← Complex.ofReal_sub, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr _), abs_sub_comm]
    have hm := hmom k (Finset.mem_range.mp hk)
    have hε : 0 ≤ ε := (abs_nonneg _).trans hm
    refine (mul_le_mul (hak k) (mul_le_mul_of_nonneg_left hm (pow_pos hr _).le)
      (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [div_pow, pow_succ]
    ring
  have key : (∫ t in c - r..c + r, f t) -
      ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ) =
      ((∫ t in c - r..c + r, f t) - ∫ t in c - r..c + r, P t) +
      ((∫ t in c - r..c + r, P t) -
        ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)) -
      ((∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ)) -
        ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)) := by ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h1 h3) h2).trans (le_of_eq ?_)
  rw [hE]; ring

/-! ### The data -/

noncomputable def qx (q : Quad) (i : ℕ) : ℝ := (q.X.getD i 0 : ℝ) / 2 ^ 420
noncomputable def qw (q : Quad) (i : ℕ) : ℝ := (q.W.getD i 0 : ℝ) / 2 ^ 420

structure QuadOk (q : Quad) : Prop where
  nq : q.nq = 180
  node_le : ∀ i < 180, |qx q i| ≤ 1
  weight_le : ∑ i ∈ Finset.range 180, |qw q i| ≤ 201 / 100
  moment : ∀ k < 360,
    |∑ i ∈ Finset.range 180, qw q i * qx q i ^ k - ∫ y in (-1 : ℝ)..1, y ^ k| ≤ (2 ^ 390)⁻¹

lemma integral_pow_sym (k : ℕ) :
    (∫ y in (-1 : ℝ)..1, y ^ k) = if k % 2 = 0 then 2 / ((k : ℝ) + 1) else 0 := by
  rw [integral_pow]
  split
  · rename_i h
    have hodd : Odd (k + 1) := (Nat.even_iff.mpr h).add_one
    rw [one_pow, hodd.neg_one_pow]; ring
  · rename_i h
    have heven : Even (k + 1) := Nat.even_add_one.mpr (by rw [Nat.even_iff]; omega)
    rw [one_pow, heven.neg_one_pow]; ring

lemma powSeq420_err (X : ℤ) (hX : |(X : ℝ)| ≤ 2 ^ 420) (k : ℕ) :
    |((iterFn (2 ^ 420) (fun _ v => (v * X) >>> (420 : ℕ)) k : ℤ) : ℝ) -
      ((X : ℝ) / 2 ^ 420) ^ k * 2 ^ 420| ≤ (k : ℝ) := by
  induction k with
  | zero => simp [iterFn]
  | succ k ih =>
    rw [iterFn]
    set v := iterFn (2 ^ 420 : ℤ) (fun _ v => (v * X) >>> (420 : ℕ)) k with hv
    have hsh : (v * X) >>> (420 : ℕ) = (v * X) / 2 ^ 420 := by
      rw [Int.shiftRight_eq_div_pow]; norm_num
    rw [hsh]
    have h := ediv_bounds (v * X) (2 ^ 420) (by positivity)
    have e420 : ((2 ^ 420 : ℤ) : ℝ) = 2 ^ 420 := by push_cast; ring
    rw [e420] at h
    have hx1 : |(X : ℝ) / 2 ^ 420| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 420), div_le_one (by positivity)]
      exact hX
    set x := (X : ℝ) / 2 ^ 420 with hxdef
    have e : (((v * X) / 2 ^ 420 : ℤ) : ℝ) - x ^ (k + 1) * 2 ^ 420 =
        -(((v * X : ℤ) : ℝ) / 2 ^ 420 - (((v * X) / 2 ^ 420 : ℤ) : ℝ)) +
        ((v : ℝ) - x ^ k * 2 ^ 420) * x := by
      rw [hxdef, pow_succ, Int.cast_mul]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg h.1, abs_mul]
    have h2 := mul_le_mul ih hx1 (abs_nonneg _) (Nat.cast_nonneg k)
    push_cast
    push_cast at h h2
    linarith [h.2]

theorem quadOk_of_check (s : String) (hs : checkQuad s = true) : QuadOk (parseQuad s) := by
  unfold checkQuad at hs
  dsimp only at hs
  set q := parseQuad s with hq
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hs
  obtain ⟨⟨⟨hn, hX⟩, hW⟩, hm⟩ := hs
  have hXi : ∀ i < 180, |((q.X.getD i 0 : ℤ) : ℝ)| ≤ 2 ^ 420 := by
    intro i hi
    have h := allUpto_spec hX i (by omega)
    rw [decide_eq_true_iff] at h
    rw [← RB.abs_natAbs_cast]
    exact_mod_cast h
  have h420 : (0 : ℝ) < 2 ^ 420 := by positivity
  have hnode : ∀ i < 180, |qx q i| ≤ 1 := by
    intro i hi
    unfold qx
    rw [abs_div, abs_of_pos h420, div_le_one h420]
    exact hXi i hi
  have hweight : ∑ i ∈ Finset.range 180, |qw q i| ≤ 201 / 100 := by
    rw [sumInt_eq, hn] at hW
    have h1 : (∑ i ∈ Finset.range 180, ((q.W.getD i 0).natAbs : ℤ)) * 100 ≤ 201 * 2 ^ 420 := by
      have := Int.mul_le_of_le_ediv (by norm_num : (0 : ℤ) < 100) hW
      exact this
    have h2 : (∑ i ∈ Finset.range 180, |((q.W.getD i 0 : ℤ) : ℝ)|) * 100 ≤ 201 * 2 ^ 420 := by
      have h3 : ((∑ i ∈ Finset.range 180, ((q.W.getD i 0).natAbs : ℤ) : ℤ) : ℝ) =
          ∑ i ∈ Finset.range 180, |((q.W.getD i 0 : ℤ) : ℝ)| := by
        rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_natCast, RB.abs_natAbs_cast]
      rw [← h3]
      exact_mod_cast h1
    have h4 : ∀ i, |qw q i| = |((q.W.getD i 0 : ℤ) : ℝ)| / 2 ^ 420 := by
      intro i; unfold qw; rw [abs_div, abs_of_pos h420]
    simp_rw [h4]
    rw [← Finset.sum_div, div_le_iff₀ h420]
    linarith
  refine ⟨hn, hnode, hweight, fun k hk => ?_⟩
  have h := allUpto_spec hm k hk
  rw [decide_eq_true_iff] at h
  set v : ℕ → ℤ := fun i => iterFn (2 ^ 420) (fun _ v => (v * q.X.getD i 0) >>> (420 : ℕ)) k
    with hv
  have hS : sumInt (fun i => (q.W.getD i 0 *
      aget (aget (memo q.nq fun i => powSeq420 (q.X.getD i 0)) i) k) >>> (420 : ℕ)) q.nq =
      ∑ i ∈ Finset.range 180, (q.W.getD i 0 * v i) / 2 ^ 420 := by
    rw [sumInt_eq, hn]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [aget_memo _ hi', powSeq420, aget_iterArr _ _ (show k ≤ 359 by omega),
      Int.shiftRight_eq_div_pow]
    norm_num [hv]
  rw [hS] at h
  set S : ℤ := ∑ i ∈ Finset.range 180, (q.W.getD i 0 * v i) / 2 ^ 420 with hSdef
  -- rounding errors
  have herr : |(S : ℝ) - (∑ i ∈ Finset.range 180, qw q i * qx q i ^ k) * 2 ^ 420| ≤ 1300 := by
    have e : (S : ℝ) - (∑ i ∈ Finset.range 180, qw q i * qx q i ^ k) * 2 ^ 420 =
        ∑ i ∈ Finset.range 180,
          (-((((q.W.getD i 0 * v i : ℤ)) : ℝ) / 2 ^ 420 -
              (((q.W.getD i 0 * v i) / 2 ^ 420 : ℤ) : ℝ)) +
            qw q i * ((v i : ℝ) - qx q i ^ k * 2 ^ 420)) := by
      rw [hSdef, Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold qw
      rw [Int.cast_mul (q.W.getD i 0)]
      ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ i ∈ Finset.range 180,
        |(-((((q.W.getD i 0 * v i : ℤ)) : ℝ) / 2 ^ 420 -
              (((q.W.getD i 0 * v i) / 2 ^ 420 : ℤ) : ℝ)) +
            qw q i * ((v i : ℝ) - qx q i ^ k * 2 ^ 420))| ≤ 1 + |qw q i| * k := by
      intro i hi
      have h1 := ediv_bounds (q.W.getD i 0 * v i) (2 ^ 420) (by positivity)
      have e420 : ((2 ^ 420 : ℤ) : ℝ) = 2 ^ 420 := by push_cast; ring
      rw [e420] at h1
      have h2 := powSeq420_err (q.X.getD i 0) (hXi i (Finset.mem_range.mp hi)) k
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_of_nonneg h1.1]; exact h1.2
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [hv]; exact h2
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hk' : (k : ℝ) ≤ 359 := by exact_mod_cast (by omega : k ≤ 359)
    have h3 := mul_le_mul hweight hk' (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 201 / 100)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    linarith
  -- the computed moment
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hS2 : |(S : ℝ) - (∫ y in (-1 : ℝ)..1, y ^ k) * 2 ^ 420| ≤ 2 ^ 29 := by
    rw [integral_pow_sym]
    have h' : (((S * ((k + 1 : ℕ) : ℤ) -
        (if k % 2 = 0 then 2 * 2 ^ 420 else 0)).natAbs : ℕ) : ℝ) ≤ 2 ^ 29 * ((k : ℝ) + 1) := by
      exact_mod_cast h
    rw [RB.abs_natAbs_cast] at h'
    have e : (S : ℝ) - (if k % 2 = 0 then 2 / ((k : ℝ) + 1) else 0) * 2 ^ 420 =
        ((((S * ((k + 1 : ℕ) : ℤ) - (if k % 2 = 0 then 2 * 2 ^ 420 else 0)) : ℤ)) : ℝ) /
          ((k : ℝ) + 1) := by
      rw [eq_div_iff hk1.ne']
      split
      · push_cast; field_simp
      · push_cast; ring
    rw [e, abs_div, abs_of_pos hk1, div_le_iff₀ hk1]
    exact h'
  have htot : |(∑ i ∈ Finset.range 180, qw q i * qx q i ^ k - ∫ y in (-1 : ℝ)..1, y ^ k) *
      2 ^ 420| ≤ 2 ^ 30 := by
    have e : (∑ i ∈ Finset.range 180, qw q i * qx q i ^ k - ∫ y in (-1 : ℝ)..1, y ^ k) * 2 ^ 420 =
        ((S : ℝ) - (∫ y in (-1 : ℝ)..1, y ^ k) * 2 ^ 420) -
        ((S : ℝ) - (∑ i ∈ Finset.range 180, qw q i * qx q i ^ k) * 2 ^ 420) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add hS2 herr).trans (by norm_num))
  rw [abs_mul, abs_of_pos h420] at htot
  rw [inv_eq_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 390)]
  have h30 : (2 : ℝ) ^ 420 = 2 ^ 390 * 2 ^ 30 := by rw [← pow_add]
  rw [h30, ← mul_assoc] at htot
  have p : (0 : ℝ) < 2 ^ 30 := by positivity
  have h2 := htot.trans_eq (one_mul (2 ^ 30 : ℝ)).symm
  exact le_of_mul_le_mul_right h2 p

/-- Error of the quadrature on `[j/6, (j+1)/6]`. -/
theorem quad_piece {q : Quad} (hq : QuadOk q) {f : ℂ → ℂ} {c M : ℝ}
    (hf : ∀ t ∈ closedBall (c : ℂ) (1 / 6), DifferentiableAt ℂ f t)
    (hM : ∀ t ∈ closedBall (c : ℂ) (1 / 6), ‖f t‖ ≤ M) :
    ‖(∫ t in c - 1 / 12..c + 1 / 12, f t) -
        ∑ i ∈ Finset.range 180, ((qw q i / 12 : ℝ) : ℂ) * f ((c + qx q i / 12 : ℝ) : ℂ)‖ ≤
      M * (2 ^ 360)⁻¹ := by
  have h := quad_error (f := f) (c := c) (r := 1 / 12) (R := 1 / 6) (M := M) (ε := (2 ^ 390)⁻¹)
    (by norm_num) (by norm_num) hf hM (n := 180) (D := 360) (qx q) (qw q) hq.node_le hq.moment
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self (by norm_num)))
  have e : (∑ i ∈ Finset.range 180, ((1 / 12 * qw q i : ℝ) : ℂ) *
        f ((c + 1 / 12 * qx q i : ℝ) : ℂ)) =
      ∑ i ∈ Finset.range 180, ((qw q i / 12 : ℝ) : ℂ) * f ((c + qx q i / 12 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    · ring
    · ring
  rw [e] at h
  refine h.trans ?_
  have e2 : (1 / 12 : ℝ) / (1 / 6) = 1 / 2 := by norm_num
  rw [e2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hgeom : ∑ k ∈ Finset.range 360, (1 / 2 : ℝ) ^ k ≤ 2 := sum_geometric_two_le 360
  have hb : (2 + ∑ i ∈ Finset.range 180, |qw q i|) * ((1 / 2 : ℝ) ^ 360 / (1 / 2)) +
      (2 ^ 390)⁻¹ * ∑ k ∈ Finset.range 360, (1 / 2 : ℝ) ^ k ≤ 12 * (2 ^ 360)⁻¹ := by
    have h1 : (2 + ∑ i ∈ Finset.range 180, |qw q i|) ≤ 2 + 201 / 100 := by linarith [hq.weight_le]
    have h2 : (1 / 2 : ℝ) ^ 360 / (1 / 2) = 2 * (2 ^ 360)⁻¹ := by
      rw [one_div_pow]; ring
    have h3 : (2 ^ 390 : ℝ)⁻¹ * ∑ k ∈ Finset.range 360, (1 / 2 : ℝ) ^ k ≤ (2 ^ 360)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans ?_
      have : (2 ^ 390 : ℝ) = 2 ^ 360 * 2 ^ 30 := by rw [← pow_add]
      rw [this, mul_inv, mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (2 ^ 360)⁻¹ by positivity)
    have p : (0 : ℝ) < (2 ^ 360)⁻¹ := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_)
  ring

end LJCheck
