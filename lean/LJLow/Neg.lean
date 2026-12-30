import LJLow.ProofPress
import LJLocal.Numeric
import Mathlib.Order.Interval.Finset.Box

/-!
# Lemma 15.1: the zero of the potential and the spacing

For `m = 12`, `3 < n < 12` the zero `r₀` of `V` satisfies `0.85 < r₀ < a < 1`.  Everything follows from the estimate `Z(3) < 12`.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LJ.LowStatement
open OAI.SharpPlanar (hexNat)

namespace NG

/-- An upper bound for `10⁶ h^{-3/2}`, by Newton's method (checked by computation below). -/
def ub (h : ℕ) : ℕ := (List.range 40).foldl (fun x _ => (x + 10 ^ 12 / h ^ 3 / x) / 2 + 1) (10 ^ 6)

/-- The points of the boxes with radius `1, …, 5`. -/
def bx : Finset (ℤ × ℤ) := (Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).filter (· ≠ 0)

lemma ub_check : (∀ p ∈ bx, 10 ^ 12 ≤ ub (hexNat p) ^ 2 * hexNat p ^ 3) ∧ ∑ p ∈ bx, ub (hexNat p) ≤ 9720000 := by
  decide +kernel

/-- `h^{-3/2}`. -/
noncomputable def g (p : ℤ × ℤ) : ℝ := (hexNat p : ℝ) ^ (-(3 / 2) : ℝ)

lemma rpow_le {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (H : 1 ≤ c ^ 2 * h ^ 3) : h ^ (-(3 / 2) : ℝ) ≤ c := by
  have h1 : (h ^ (-(3 / 2) : ℝ)) ^ 2 * h ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_natCast h 3, ← Real.rpow_add hh]
    norm_num
  have h2 : 0 < h ^ 3 := by positivity
  have h3 : (h ^ (-(3 / 2) : ℝ)) ^ 2 ≤ c ^ 2 := by
    by_contra h4
    push Not at h4
    have := mul_lt_mul_of_pos_right h4 h2
    linarith
  exact (sq_le_sq₀ (Real.rpow_nonneg hh.le _) hc).mp h3

lemma g_zero : g 0 = 0 := by
  have : hexNat (0 : ℤ × ℤ) = 0 := by decide
  unfold g; rw [this]; push_cast; exact Real.zero_rpow (by norm_num)

lemma g_nonneg (p : ℤ × ℤ) : 0 ≤ g p := Real.rpow_nonneg (by positivity) _

lemma hexNat_ge_box {k : ℕ} {p : ℤ × ℤ} (hp : p ∈ (Finset.box k : Finset (ℤ × ℤ))) :
    3 / 4 * (k : ℝ) ^ 2 ≤ hexNat p := by
  rw [Int.mem_box] at hp
  rw [hexNat_cast]
  have h1 : (k : ℝ) = |(p.1 : ℝ)| ∨ (k : ℝ) = |(p.2 : ℝ)| := by
    rcases max_choice p.1.natAbs p.2.natAbs with h | h
    · left; rw [← hp, h, Nat.cast_natAbs, Int.cast_abs]
    · right; rw [← hp, h, Nat.cast_natAbs, Int.cast_abs]
  rcases h1 with h | h <;> rw [h, sq_abs]
  · nlinarith [sq_nonneg ((p.1 : ℝ) + 2 * p.2)]
  · nlinarith [sq_nonneg (2 * (p.1 : ℝ) + p.2)]

lemma g_box {k : ℕ} (hk : k ≠ 0) {p : ℤ × ℤ} (hp : p ∈ (Finset.box k : Finset (ℤ × ℤ))) :
    g p ≤ 154 / 100 / (k : ℝ) ^ 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h1 := hexNat_ge_box hp
  have h2 : (0 : ℝ) < hexNat p := lt_of_lt_of_le (by positivity) h1
  refine rpow_le h2 (by positivity) ?_
  have h3 : (3 / 4 * (k : ℝ) ^ 2) ^ 3 ≤ (hexNat p : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h4 : (154 / 100 / (k : ℝ) ^ 3) ^ 2 * (3 / 4 * (k : ℝ) ^ 2) ^ 3 = (154 / 100) ^ 2 * (3 / 4) ^ 3 := by
    field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (154 / 100 / (k : ℝ) ^ 3))
  rw [h4] at h5
  refine le_trans ?_ h5
  norm_num

/-- The points of the square of radius `N`. -/
def Bx (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ × ℤ)) N

lemma Bx_mono {M N : ℕ} (h : M ≤ N) : Bx M ⊆ Bx N := by
  have h1 : (M : ℤ × ℤ) ≤ N := by exact_mod_cast h
  exact Finset.Icc_subset_Icc (neg_le_neg h1) h1

lemma sum_Bx {N : ℕ} (hN : 5 ≤ N) : ∑ p ∈ Bx N, g p ≤ 972 / 100 + 1232 / 100 * (2 / 11 - 1 / ((N : ℝ) + 1 / 2)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h0 : ∑ p ∈ Bx 5, g p = ∑ p ∈ bx, g p := by
      have : bx = (Bx 5).filter (· ≠ 0) := by decide +kernel
      rw [this]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_).symm
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hx, fun h0 => h (h0 ▸ g_zero)⟩)
    rw [h0]
    have h1 : ∑ p ∈ bx, g p ≤ ∑ p ∈ bx, (ub (hexNat p) : ℝ) / 10 ^ 6 := Finset.sum_le_sum fun p hp => by
      have h2 : (10 : ℝ) ^ 12 ≤ (ub (hexNat p) : ℝ) ^ 2 * (hexNat p : ℝ) ^ 3 := by exact_mod_cast ub_check.1 p hp
      have hp0 : p ≠ 0 := (Finset.mem_filter.mp hp).2
      have h3 := one_le_hexNat ⟨p, hp0⟩
      refine rpow_le (by linarith) (by positivity) ?_
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    refine h1.trans ?_
    rw [← Finset.sum_div]
    have h2 : (∑ p ∈ bx, (ub (hexNat p) : ℝ)) ≤ 9720000 := by exact_mod_cast ub_check.2
    norm_num
    linarith
  | succ N hN ih =>
    have h1 : Bx (N + 1) = Finset.box (N + 1) ∪ Bx N := (Finset.box_succ_union_prod N).symm
    have h2 : Disjoint (Finset.box (N + 1) : Finset (ℤ × ℤ)) (Bx N) := Finset.disjoint_box_succ_prod N
    rw [h1, Finset.sum_union h2]
    have h3 : ∑ p ∈ (Finset.box (N + 1) : Finset (ℤ × ℤ)), g p ≤ 1232 / 100 / ((N : ℝ) + 1) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun p hp => g_box (Nat.succ_ne_zero N) hp).trans (le_of_eq ?_)
      rw [Int.card_box (Nat.succ_ne_zero N), nsmul_eq_mul]
      push_cast
      field_simp
      norm_num
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have h4 : 1232 / 100 / ((N : ℝ) + 1) ^ 2 ≤ 1232 / 100 * (1 / ((N : ℝ) + 1 / 2) - 1 / (((N + 1 : ℕ) : ℝ) + 1 / 2)) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma Z_eq_g : Gen.Z 3 = ∑' p : NZ, g p.1 := by
  rw [Gen.Z_eq]
  rfl

theorem Z3_lt : Gen.Z 3 < 12 := by
  rw [Z_eq_g]
  refine lt_of_le_of_lt (Real.tsum_le_of_sum_le (c := 11.97) (fun p => g_nonneg _) fun T => ?_) (by norm_num)
  obtain ⟨N, hN5, hN⟩ : ∃ N : ℕ, 5 ≤ N ∧ T.image Subtype.val ⊆ Bx N := by
    refine ⟨5 + ∑ p ∈ T, (p.1.1.natAbs + p.1.2.natAbs), by omega, fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have h1 := Finset.single_le_sum (f := fun p : NZ => p.1.1.natAbs + p.1.2.natAbs) (fun _ _ => Nat.zero_le _) hp
    unfold Bx
    rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_natCast, Prod.snd_natCast]
    omega
  have h1 : ∑ p ∈ T, g p.1 = ∑ p ∈ T.image Subtype.val, g p :=
    (Finset.sum_image fun _ _ _ _ h => Subtype.val_injective h).symm
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun p _ _ => g_nonneg p).trans ((sum_Bx hN5).trans ?_)
  have h2 : 0 ≤ 1 / ((N : ℝ) + 1 / 2) := by positivity
  linarith

/-- The number of the shortest vectors. -/
lemma tsum_one : (Summable fun p : NZ => if hexNat p.1 = 1 then (1 : ℝ) else 0) ∧
    ∑' p : NZ, (if hexNat p.1 = 1 then (1 : ℝ) else 0) = 6 := by
  have h0 : ∀ p : ℤ × ℤ, hexNat p = 1 → p ∈ bx := fun p hp => by
    have h1 := hexNat_ge_half p
    rw [hp] at h1
    have h2 : p.1 ^ 2 + p.2 ^ 2 ≤ 2 := by
      have : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 := by push_cast at h1; linarith
      exact_mod_cast this
    have h3 : p ≠ 0 := by rintro rfl; revert hp; decide
    have h4 : -5 ≤ p.1 ∧ p.1 ≤ 5 := ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩
    have h5 : -5 ≤ p.2 ∧ p.2 ≤ 5 := ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h4, Finset.mem_Icc.mpr h5⟩, h3⟩
  have h1 : HasSum (fun p : ℤ × ℤ => if hexNat p = 1 then (1 : ℝ) else 0) 6 := by
    have h2 : HasSum (fun p : ℤ × ℤ => if hexNat p = 1 then (1 : ℝ) else 0) (∑ p ∈ bx, if hexNat p = 1 then (1 : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero fun p hp => ite_eq_right fun h => hp (h0 p h)
    have h3 : ∑ p ∈ bx, (if hexNat p = 1 then (1 : ℝ) else 0) = 6 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
      have : (bx.filter fun p => hexNat p = 1).card = 6 := by decide +kernel
      rw [this]; norm_num
    rwa [h3] at h2
  have h2 : HasSum (fun p : NZ => if hexNat p.1 = 1 then (1 : ℝ) else 0) 6 := by
    refine (hasSum_subtype_iff_of_support_subset (s := {p : ℤ × ℤ | p ≠ 0}) (f := fun p : ℤ × ℤ => if hexNat p = 1 then (1 : ℝ) else 0)
      fun p hp => ?_).mpr h1
    rintro rfl
    refine hp ?_
    have : hexNat (0 : ℤ × ℤ) = 0 := by decide
    simp [this]
  exact ⟨h2.summable, h2.tsum_eq⟩

lemma Z_term (s : ℝ) : Gen.Z s = ∑' p : NZ, (hexNat p.1 : ℝ) ^ (-(s / 2)) := Gen.Z_eq s

lemma summable_term {s : ℝ} (hs : 2 < s) : Summable fun p : NZ => (hexNat p.1 : ℝ) ^ (-(s / 2)) :=
  summable_Zs (by linarith)

lemma hexNat_cases (p : NZ) : (hexNat p.1 : ℝ) = 1 ∨ (3 : ℝ) ≤ hexNat p.1 := by
  have h1 : 0 < hexNat p.1 := OAI.SharpPlanar.hexNat_pos p.2
  have h2 := LJ.Local.hexNat_ne_two p.1
  by_cases h : hexNat p.1 = 1
  · left; exact_mod_cast h
  · right; exact_mod_cast (show 3 ≤ hexNat p.1 by omega)

lemma one_lt_log {h : ℝ} (hh : 3 ≤ h) : 1 < Real.log h := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_three]

theorem mul_Z_lt {n : ℝ} (hn : 3 ≤ n) (hn' : n < 12) : n * Gen.Z n < 12 * Gen.Z 12 := by
  have hZ := Z3_lt
  obtain ⟨hs1, h1⟩ := tsum_one
  have h12 := LJ.Local.z12_sharp.1
  have hZ12 : Gen.Z 12 = zetaA2 12 := by rw [Gen.Z_eq, LJ.zetaA2_twelve]; norm_num [Zs]
  rw [Z_term] at hZ
  have hs3 := summable_term (s := 3) (by norm_num)
  have hsn := summable_term (s := n) (by linarith)
  have hs12 := summable_term (s := 12) (by norm_num)
  rcases le_total n 9 with h9 | h9
  · have h2 : n * Gen.Z n ≤ 3 * ∑' p : NZ, (hexNat p.1 : ℝ) ^ (-(3 / 2) : ℝ) + (n - 3) * 6 := by
      rw [Z_term, ← tsum_mul_left, ← tsum_mul_left, ← h1, ← tsum_mul_left, ← (hs3.mul_left _).tsum_add (hs1.mul_left _)]
      refine (hsn.mul_left _).tsum_le_tsum (fun p => ?_) ((hs3.mul_left _).add (hs1.mul_left _))
      rcases hexNat_cases p with h | h
      · have h3 : hexNat p.1 = 1 := by exact_mod_cast h
        rw [ite_eq_left h3, h, Real.one_rpow, Real.one_rpow]; linarith
      · have h0 : (0 : ℝ) < hexNat p.1 := by linarith
        have h3 : ¬ hexNat p.1 = 1 := fun h4 => by rw [h4] at h; norm_num at h
        rw [ite_eq_right h3, mul_zero, add_zero]
        have h4 : (hexNat p.1 : ℝ) ^ (-(3 / 2) : ℝ) = (hexNat p.1 : ℝ) ^ (-(n / 2)) * (hexNat p.1 : ℝ) ^ ((n - 3) / 2) := by
          rw [← Real.rpow_add h0]; congr 1; ring
        have h5 : 1 + (n - 3) / 2 ≤ (hexNat p.1 : ℝ) ^ ((n - 3) / 2) := by
          rw [Real.rpow_def_of_pos h0]
          have h6 := Real.add_one_le_exp (Real.log (hexNat p.1) * ((n - 3) / 2))
          have h7 := mul_le_mul_of_nonneg_right (one_lt_log h).le (show 0 ≤ (n - 3) / 2 by linarith)
          linarith
        rw [h4]
        have h6 := Real.rpow_nonneg h0.le (-(n / 2))
        nlinarith
    rw [hZ12]
    linarith
  · have h2 : n * Gen.Z n ≤ 12 * Gen.Z 12 + (12 - n) * (8 / 10 * (∑' p : NZ, (hexNat p.1 : ℝ) ^ (-(3 / 2) : ℝ)) - 18 / 10 * 6) := by
      have e : 12 * Gen.Z 12 + (12 - n) * (8 / 10 * (∑' p : NZ, (hexNat p.1 : ℝ) ^ (-(3 / 2) : ℝ)) - 18 / 10 * 6) =
          ∑' p : NZ, (12 * (hexNat p.1 : ℝ) ^ (-(12 / 2) : ℝ) + (12 - n) * (8 / 10 * (hexNat p.1 : ℝ) ^ (-(3 / 2) : ℝ) -
            18 / 10 * (if hexNat p.1 = 1 then (1 : ℝ) else 0))) := by
        rw [(hs12.mul_left _).tsum_add (((hs3.mul_left _).sub (hs1.mul_left _)).mul_left _), tsum_mul_left, tsum_mul_left,
          (hs3.mul_left _).tsum_sub (hs1.mul_left _), tsum_mul_left, tsum_mul_left, h1, Z_term]
      rw [e, Z_term, ← tsum_mul_left]
      refine (hsn.mul_left _).tsum_le_tsum (fun p => ?_) ((hs12.mul_left _).add (((hs3.mul_left _).sub (hs1.mul_left _)).mul_left _))
      rcases hexNat_cases p with h | h
      · have h3 : hexNat p.1 = 1 := by exact_mod_cast h
        rw [ite_eq_left h3, h, Real.one_rpow, Real.one_rpow, Real.one_rpow]; linarith
      · have h0 : (0 : ℝ) < hexNat p.1 := by linarith
        have h3 : ¬ hexNat p.1 = 1 := fun h4 => by rw [h4] at h; norm_num at h
        rw [ite_eq_right h3, mul_zero, sub_zero]
        have h4 : (hexNat p.1 : ℝ) ^ (-(3 / 2) : ℝ) = (hexNat p.1 : ℝ) ^ (-(n / 2)) * (hexNat p.1 : ℝ) ^ ((n - 3) / 2) := by
          rw [← Real.rpow_add h0]; congr 1; ring
        have h5 : (hexNat p.1 : ℝ) ^ (-(12 / 2) : ℝ) = (hexNat p.1 : ℝ) ^ (-(n / 2)) * (hexNat p.1 : ℝ) ^ (-((12 - n) / 2)) := by
          rw [← Real.rpow_add h0]; congr 1; ring
        have h6 : 1 - Real.log (hexNat p.1) * ((12 - n) / 2) ≤ (hexNat p.1 : ℝ) ^ (-((12 - n) / 2)) := by
          rw [Real.rpow_def_of_pos h0]
          have := Real.add_one_le_exp (Real.log (hexNat p.1) * -((12 - n) / 2))
          linarith
        have h7 : (hexNat p.1 : ℝ) ^ 3 ≤ (hexNat p.1 : ℝ) ^ ((n - 3) / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        have h8 := Real.log_le_sub_one_of_pos h0
        have h9' : 6 * Real.log (hexNat p.1) - 1 ≤ 8 / 10 * (hexNat p.1 : ℝ) ^ ((n - 3) / 2) := by
          have h10 : 9 * (hexNat p.1 : ℝ) ≤ (hexNat p.1 : ℝ) ^ 3 := by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h)]
          linarith
        have h10 := mul_le_mul_of_nonneg_left h9' (show 0 ≤ 12 - n by linarith)
        rw [h4, h5]
        have h11 := Real.rpow_nonneg h0.le (-(n / 2))
        have h12 : n ≤ 12 * (hexNat p.1 : ℝ) ^ (-((12 - n) / 2)) + (12 - n) * (8 / 10 * (hexNat p.1 : ℝ) ^ ((n - 3) / 2)) := by
          nlinarith
        have h13 := mul_le_mul_of_nonneg_right h12 h11
        linarith
    have h3 : (12 - n) * (8 / 10 * (∑' p : NZ, (hexNat p.1 : ℝ) ^ (-(3 / 2) : ℝ)) - 18 / 10 * 6) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

/-- The zero of the potential `V` with the exponents `12, n`. -/
noncomputable def r0 (n : ℝ) : ℝ := (n / 12) ^ (1 / (12 - n))

end NG

open NG

/-- **Lemma 15.1.** `0.85 < r₀ < a < 1`, and `ρ₀ < 1.6`. -/
theorem spacing_window {n : ℝ} (hn : 3 ≤ n) (hn' : n < 12) :
    0.85 < r0 n ∧ r0 n < Gen.spacing 12 n ∧ Gen.spacing 12 n < 1 ∧ rhoGround 12 n < 1.6 := by
  have hZ := mul_Z_lt hn hn'
  have hZn := Gen.Zn_pos (n := n) (by linarith)
  have hZ12 := Gen.Zn_pos (n := 12) (by norm_num)
  have h12 : 0 < 1 / (12 - n) := by apply one_div_pos.mpr; linarith
  have hr : 0.85 < r0 n := by
    have h1 : (1 / 4 : ℝ) ^ ((12 - n) / 9) ≤ n / 12 := by
      have h2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := (12 - n) / 9) (w₂ := (n - 3) / 9) (p₁ := 1 / 4) (p₂ := 1)
        (by linarith) (by linarith) (by norm_num) (by norm_num) (by ring)
      rw [Real.one_rpow, mul_one] at h2
      linarith
    have h2 : ((1 / 4 : ℝ) ^ ((12 - n) / 9)) ^ (1 / (12 - n)) = (1 / 4 : ℝ) ^ (1 / 9 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      have : 12 - n ≠ 0 := by linarith
      field_simp
    have h3 := Real.rpow_le_rpow (by positivity) h1 h12.le
    rw [h2] at h3
    refine lt_of_lt_of_le ?_ h3
    refine lt_of_pow_lt_pow_left₀ 9 (by positivity) ?_
    rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ (1 / 9 : ℝ)) 9, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha : r0 n < Gen.spacing 12 n := by
    refine Real.rpow_lt_rpow (by positivity) ?_ h12
    rw [div_lt_div_iff₀ (by norm_num) hZn]
    linarith
  refine ⟨hr, ha, ?_, ?_⟩
  · refine Real.rpow_lt_one (by positivity) ?_ h12
    rw [div_lt_one hZn, Z_term, Z_term]
    have hi : (hexNat ((1, 1) : ℤ × ℤ) : ℝ) = 3 := by
      have : hexNat ((1, 1) : ℤ × ℤ) = 3 := by decide
      rw [this]; norm_num
    refine Summable.tsum_lt_tsum (i := ⟨(1, 1), by decide⟩) (fun p => ?_) ?_ (summable_term (by norm_num)) (summable_term (by linarith))
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_hexNat p) (by linarith)
    · change (hexNat ((1, 1) : ℤ × ℤ) : ℝ) ^ _ < (hexNat ((1, 1) : ℤ × ℤ) : ℝ) ^ _
      rw [hi]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  · unfold rhoGround
    have h1 : 1.732 < √(3 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : 0.85 < Gen.spacing 12 n := hr.trans ha
    have h3 : (0.85 : ℝ) ^ 2 < Gen.spacing 12 n ^ 2 := pow_lt_pow_left₀ h2 (by norm_num) two_ne_zero
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

end LJ.Low
