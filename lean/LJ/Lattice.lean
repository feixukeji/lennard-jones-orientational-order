import LJ.Statement
import Mathlib.Analysis.PSeries
import OAI.Analysis.PlanarPacking.HexLattice

/-!
# Lattice sums of the triangular lattice

Summability, positivity of the zeta values, the bound `aLJ ^ 6 > 1/2`, the profile
`W` of the Lennard-Jones potential in the variable `s = r² / a²`, and the stationarity
identity of the optimal spacing.
-/

namespace LJ

open OAI.SharpPlanar (hexNat hexForm)
open scoped BigOperators

/-- Nonzero integer vectors. -/
abbrev NZ := {p : ℤ × ℤ // p ≠ 0}

lemma hexNat_cast (p : ℤ × ℤ) :
    (hexNat p : ℝ) = (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * p.2 + (p.2 : ℝ) ^ 2 := by
  exact_mod_cast OAI.SharpPlanar.hexNat_coe p

lemma norm_triPoint_sq (a : ℝ) (p : ℤ × ℤ) : ‖triPoint a p‖ ^ 2 = a ^ 2 * hexNat p := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [triPoint, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hexNat_cast]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (a ^ 2 * (p.2 : ℝ) ^ 2 / 4) * h3

lemma norm_triPoint {a : ℝ} (ha : 0 ≤ a) (p : ℤ × ℤ) :
    ‖triPoint a p‖ = a * Real.sqrt (hexNat p) := by
  have h := norm_triPoint_sq a p
  calc ‖triPoint a p‖ = Real.sqrt (‖triPoint a p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = a * Real.sqrt (hexNat p) := by
      rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

lemma one_le_hexNat (p : NZ) : (1 : ℝ) ≤ hexNat p.1 := by
  exact_mod_cast OAI.SharpPlanar.hexNat_pos p.2

lemma hexNat_ge_half (p : ℤ × ℤ) : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2 ≤ hexNat p := by
  rw [hexNat_cast]
  nlinarith [sq_nonneg ((p.1 : ℝ) + p.2)]

lemma summable_int_inv_sq : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2 / 2)⁻¹) := by
  have h : Summable (fun n : ℤ => 2 * (1 / (n : ℝ) ^ 2) + if n = 0 then (1 : ℝ) else 0) := by
    refine ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left 2).add ?_
    exact (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  by_cases hn : n = 0
  · simp [hn]
  · have h0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      positivity
    rw [if_neg hn, add_zero]
    have h2 : 2 * (1 / (n : ℝ) ^ 2) = ((n : ℝ) ^ 2 / 2)⁻¹ := by field_simp
    rw [h2]
    exact inv_anti₀ (by positivity) (by linarith)

/-- The basic summable majorant on the lattice. -/
lemma summable_hex_majorant : Summable (fun p : ℤ × ℤ => ((1 + (hexNat p : ℝ)) ^ 2)⁻¹) := by
  have h := summable_int_inv_sq.mul_of_nonneg summable_int_inv_sq
    (fun n => by positivity) (fun n => by positivity)
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) h
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have hh := hexNat_ge_half p
  have h1 : 0 ≤ (p.1 : ℝ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (p.2 : ℝ) ^ 2 := sq_nonneg _
  have h3 : 1 + (p.1 : ℝ) ^ 2 / 2 ≤ 1 + (hexNat p : ℝ) := by linarith
  have h4 : 1 + (p.2 : ℝ) ^ 2 / 2 ≤ 1 + (hexNat p : ℝ) := by linarith
  calc (1 + (p.1 : ℝ) ^ 2 / 2) * (1 + (p.2 : ℝ) ^ 2 / 2)
      ≤ (1 + (hexNat p : ℝ)) * (1 + (hexNat p : ℝ)) :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = (1 + (hexNat p : ℝ)) ^ 2 := by ring

lemma summable_hex_of_bound {f : ℤ × ℤ → ℝ} (C : ℝ)
    (hf : ∀ p, |f p| ≤ C / (1 + (hexNat p : ℝ)) ^ 2) : Summable f := by
  refine Summable.of_norm_bounded (summable_hex_majorant.mul_left C) (fun p => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv]
  exact hf p

lemma summable_hex_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun p : NZ => ((hexNat p.1 : ℝ) ^ k)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    ((summable_hex_majorant.mul_left 4).subtype _)
  have h1 := one_le_hexNat p
  have h2 : (hexNat p.1 : ℝ) ^ 2 ≤ (hexNat p.1 : ℝ) ^ k := pow_le_pow_right₀ h1 hk
  have h3 : ((hexNat p.1 : ℝ) ^ k)⁻¹ ≤ ((hexNat p.1 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) h2
  refine h3.trans ?_
  simp only [Function.comp_apply]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma zetaA2_term (k : ℕ) (p : ℤ × ℤ) :
    (‖triPoint 1 p‖ ^ (2 * k))⁻¹ = ((hexNat p : ℝ) ^ k)⁻¹ := by
  rw [pow_mul, norm_triPoint_sq, one_pow, one_mul]

lemma zetaA2_eq (k : ℕ) : zetaA2 (2 * k) = ∑' p : NZ, ((hexNat p.1 : ℝ) ^ k)⁻¹ :=
  tsum_congr fun p => zetaA2_term k p.1

lemma zetaA2_six : zetaA2 6 = ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 3)⁻¹ := zetaA2_eq 3

lemma zetaA2_twelve : zetaA2 12 = ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 6)⁻¹ := zetaA2_eq 6

/-- The six shortest vectors. -/
def shell1 : Finset NZ :=
  OAI.SharpPlanar.firstShell.subtype (fun p => p ≠ 0)

lemma shell1_card : shell1.card = 6 := by
  have h : ∀ p ∈ OAI.SharpPlanar.firstShell, p ≠ (0 : ℤ × ℤ) := by
    intro p hp h0
    subst h0
    exact absurd hp (by decide)
  rw [shell1, Finset.card_subtype, Finset.filter_true_of_mem h, OAI.SharpPlanar.firstShell_card]

lemma six_le_sum_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    6 ≤ ∑' p : NZ, ((hexNat p.1 : ℝ) ^ k)⁻¹ := by
  have h := (summable_hex_inv_pow hk).sum_le_tsum shell1 (fun p _ => by positivity)
  have h1 : ∑ p ∈ shell1, ((hexNat p.1 : ℝ) ^ k)⁻¹ = 6 := by
    have : ∀ p ∈ shell1, ((hexNat p.1 : ℝ) ^ k)⁻¹ = 1 := by
      intro p hp
      rw [shell1, Finset.mem_subtype] at hp
      rw [(OAI.SharpPlanar.firstShell_iff p.1).mpr hp]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, shell1_card]
    norm_num
  linarith

lemma zetaA2_six_pos : 0 < zetaA2 6 := by
  rw [zetaA2_six]; linarith [six_le_sum_inv_pow (k := 3) (by norm_num)]

lemma zetaA2_twelve_pos : 0 < zetaA2 12 := by
  rw [zetaA2_twelve]; linarith [six_le_sum_inv_pow (k := 6) (by norm_num)]

/-! ### An elementary upper bound for `Z(6)` -/

/-- Majorant `g(0) = 1`, `g(n) = |n|⁻³`. -/
noncomputable def gmaj (n : ℤ) : ℝ := if n = 0 then 1 else (|(n : ℝ)| ^ 3)⁻¹

lemma gmaj_nonneg (n : ℤ) : 0 ≤ gmaj n := by
  unfold gmaj; split <;> positivity

lemma sum_inv_cube_le (m : ℕ) :
    ∑ n ∈ Finset.range m, (((n : ℝ) + 1) ^ 3)⁻¹ ≤ 5 / 4 := by
  have key : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), (((n : ℝ) + 1) ^ 3)⁻¹ ≤
      5 / 4 - (1 / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine le_trans (add_le_add ih le_rfl) ?_
      push_cast
      have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hk : (((m : ℝ) + 1 + 1) ^ 3)⁻¹ ≤
          1 / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) -
            1 / (2 * ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 2)) := by
        have he : 1 / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) -
              1 / (2 * ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 2)) =
            (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3))⁻¹ := by
          field_simp
          ring
        rw [he]
        refine inv_anti₀ (by positivity) ?_
        nlinarith
      linarith
  cases m with
  | zero => norm_num
  | succ m =>
    have h := key m
    have : (0 : ℝ) ≤ 1 / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by positivity
    linarith

lemma summable_gmaj_nat : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 3)⁻¹) :=
  summable_of_sum_range_le (fun n => by positivity) sum_inv_cube_le

lemma hasSum_gmaj_bound : Summable gmaj ∧ ∑' n, gmaj n ≤ 7 / 2 := by
  have hpos : ∀ n : ℕ, gmaj ((n : ℤ) + 1) = (((n : ℝ) + 1) ^ 3)⁻¹ := by
    intro n
    have h0 : ((n : ℤ) + 1) ≠ 0 := by omega
    have h1 : |(((n : ℤ) + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast; exact abs_of_nonneg (by positivity)
    rw [gmaj, if_neg h0, h1]
  have hneg : ∀ n : ℕ, gmaj (-((n : ℤ) + 1)) = (((n : ℝ) + 1) ^ 3)⁻¹ := by
    intro n
    rw [← hpos n]
    have h1 : (-((n : ℤ) + 1) = 0) ↔ ((n : ℤ) + 1 = 0) := neg_eq_zero
    unfold gmaj
    simp only [h1, Int.cast_neg, abs_neg]
  have s1 : Summable (fun n : ℕ => gmaj ((n : ℤ) + 1)) := by
    simpa only [funext hpos] using summable_gmaj_nat
  have s2 : Summable (fun n : ℕ => gmaj (-((n : ℤ) + 1))) := by
    simpa only [funext hneg] using summable_gmaj_nat
  have H := HasSum.of_add_one_of_neg_add_one (f := gmaj) s1.hasSum s2.hasSum
  refine ⟨H.summable, ?_⟩
  rw [H.tsum_eq]
  have hle : ∑' n : ℕ, (((n : ℝ) + 1) ^ 3)⁻¹ ≤ 5 / 4 :=
    Real.tsum_le_of_sum_range_le (fun n => by positivity) sum_inv_cube_le
  have h0 : gmaj 0 = 1 := by simp [gmaj]
  rw [funext hpos, funext hneg, h0]
  linarith

lemma inv_cube_hexNat_le (p : NZ) :
    ((hexNat p.1 : ℝ) ^ 3)⁻¹ ≤ gmaj p.1.1 * gmaj p.1.2 := by
  obtain ⟨⟨m, n⟩, hp⟩ := p
  have hcast := hexNat_cast (m, n)
  simp only at hcast ⊢
  have habs : ∀ k : ℤ, k ≠ 0 → (1 : ℝ) ≤ |(k : ℝ)| := by
    intro k hk
    exact_mod_cast Int.one_le_abs hk
  by_cases hm : m = 0
  · subst hm
    have hn : n ≠ 0 := by
      intro h; exact hp (by simp [h])
    have h1 := habs n hn
    have h2 : (hexNat (0, n) : ℝ) = |(n : ℝ)| ^ 2 := by
      rw [hcast, sq_abs]; push_cast; ring
    rw [gmaj, if_pos rfl, gmaj, if_neg hn, one_mul, h2, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  by_cases hn : n = 0
  · subst hn
    have h1 := habs m hm
    have h2 : (hexNat (m, 0) : ℝ) = |(m : ℝ)| ^ 2 := by
      rw [hcast, sq_abs]; push_cast; ring
    rw [gmaj, if_neg hm, gmaj, if_pos rfl, mul_one, h2, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  rw [gmaj, if_neg hm, gmaj, if_neg hn, ← mul_inv, ← mul_pow]
  have h1 := habs m hm
  have h2 := habs n hn
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 3)
  rw [hcast, ← abs_mul]
  rcases abs_cases ((m : ℝ) * n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg ((m : ℝ) - n), sq_nonneg ((m : ℝ) + n)]

lemma zetaA2_six_lt : zetaA2 6 < 12 := by
  obtain ⟨hg, hg7⟩ := hasSum_gmaj_bound
  have hprod : Summable (fun p : ℤ × ℤ => gmaj p.1 * gmaj p.2) :=
    hg.mul_of_nonneg hg gmaj_nonneg gmaj_nonneg
  have htot : ∑' p : ℤ × ℤ, gmaj p.1 * gmaj p.2 = (∑' n, gmaj n) * ∑' n, gmaj n := by
    exact (hg.tsum_mul_tsum hg hprod).symm
  have h0 : gmaj (0 : ℤ × ℤ).1 * gmaj (0 : ℤ × ℤ).2 = 1 := by simp [gmaj]
  have hsplit : ∑' p : ℤ × ℤ, gmaj p.1 * gmaj p.2 =
      1 + ∑' p : NZ, gmaj p.1.1 * gmaj p.1.2 := by
    have := hprod.sum_add_tsum_subtype_compl {(0 : ℤ × ℤ)}
    rw [Finset.sum_singleton, h0] at this
    rw [← this]
    congr 1
    exact (Equiv.subtypeEquivRight (fun p => by simp)).tsum_eq
      (fun p : NZ => gmaj p.1.1 * gmaj p.1.2)
  have hle : ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 3)⁻¹ ≤ ∑' p : NZ, gmaj p.1.1 * gmaj p.1.2 :=
    (summable_hex_inv_pow (by norm_num)).tsum_le_tsum inv_cube_hexNat_le (hprod.subtype _)
  have hn : 0 ≤ ∑' n, gmaj n := tsum_nonneg gmaj_nonneg
  have hsq : (∑' n, gmaj n) * ∑' n, gmaj n ≤ (7 / 2) * (7 / 2) :=
    mul_le_mul hg7 hg7 hn (by norm_num)
  rw [zetaA2_six]
  linarith

/-! ### The optimal spacing -/

lemma aLJ_pos : 0 < aLJ := by
  unfold aLJ
  exact Real.rpow_pos_of_pos (div_pos zetaA2_twelve_pos zetaA2_six_pos) _

lemma aLJ_pow_six : aLJ ^ 6 = zetaA2 12 / zetaA2 6 := by
  have h : 0 ≤ zetaA2 12 / zetaA2 6 := (div_pos zetaA2_twelve_pos zetaA2_six_pos).le
  unfold aLJ
  exact Real.rpow_inv_natCast_pow h (by norm_num : (6 : ℕ) ≠ 0)

lemma half_lt_aLJ_pow_six : 1 / 2 < aLJ ^ 6 := by
  rw [aLJ_pow_six, lt_div_iff₀ zetaA2_six_pos]
  have h1 := zetaA2_six_lt
  have h2 : 6 ≤ zetaA2 12 := by
    rw [zetaA2_twelve]; exact six_le_sum_inv_pow (by norm_num)
  linarith

lemma aLJ6_le_one : aLJ ^ 6 ≤ 1 := by
  rw [aLJ_pow_six, div_le_one zetaA2_six_pos, zetaA2_six, zetaA2_twelve]
  refine (summable_hex_inv_pow (by norm_num)).tsum_le_tsum (fun p => ?_)
    (summable_hex_inv_pow (by norm_num))
  have h1 := one_le_hexNat p
  have h0 : (0 : ℝ) < (hexNat p.1 : ℝ) := by linarith
  exact inv_anti₀ (pow_pos h0 3) (pow_le_pow_right₀ h1 (by norm_num))

lemma aLJ6_inv_bounds : 1 ≤ (aLJ ^ 6)⁻¹ ∧ (aLJ ^ 6)⁻¹ ≤ 2 := by
  have h1 := half_lt_aLJ_pow_six
  have h2 := aLJ6_le_one
  have h0 : (0 : ℝ) < aLJ ^ 6 := by linarith
  refine ⟨(one_le_inv₀ h0).mpr h2, ?_⟩
  rw [inv_le_comm₀ h0 (by norm_num)]
  linarith

lemma aLJ12_inv_bounds : 1 ≤ (aLJ ^ 12)⁻¹ ∧ (aLJ ^ 12)⁻¹ ≤ 4 := by
  have e : (aLJ ^ 12)⁻¹ = (aLJ ^ 6)⁻¹ * (aLJ ^ 6)⁻¹ := by rw [← mul_inv, ← pow_add]
  obtain ⟨h1, h2⟩ := aLJ6_inv_bounds
  rw [e]
  constructor <;> nlinarith

/-- The profile `W(s) = A s⁻⁶ - 2 B s⁻³` to be interpolated, together with the free data
`(c₁, d₁)`, `(c₂, d₂)` of the two coefficient lists.  The construction and its verification use
only the bounds recorded here.  The Lennard-Jones potential is the global instance `ljPot`; the
pure power `r⁻¹²` is `purePot` (`LJ/Pure.lean`). -/
class Pot where
  A : ℝ
  B : ℝ
  c₁ : ℝ
  d₁ : ℝ
  c₂ : ℝ
  d₂ : ℝ
  one_le_A : 1 ≤ A
  A_le : A ≤ 4
  B_nonneg : 0 ≤ B
  B_le : B ≤ 2
  data_le₁ : |c₁| + |d₁| ≤ 10
  data_le₂ : |c₂| + |d₂| ≤ 10

lemma Pot.A_pos [Pot] : 0 < Pot.A := one_pos.trans_le Pot.one_le_A

lemma potA_bounds [Pot] : 1 ≤ Pot.A ∧ Pot.A ≤ 4 := ⟨Pot.one_le_A, Pot.A_le⟩
lemma potB_bounds [Pot] : 0 ≤ Pot.B ∧ Pot.B ≤ 2 := ⟨Pot.B_nonneg, Pot.B_le⟩

/-- The `(12,6)` potential at its optimal spacing. -/
noncomputable instance ljPot : Pot where
  A := (aLJ ^ 12)⁻¹
  B := (aLJ ^ 6)⁻¹
  c₁ := 19 / 10
  d₁ := 8
  c₂ := 4
  d₂ := -39 / 10
  one_le_A := aLJ12_inv_bounds.1
  A_le := aLJ12_inv_bounds.2
  B_nonneg := zero_le_one.trans aLJ6_inv_bounds.1
  B_le := aLJ6_inv_bounds.2
  data_le₁ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 19 / 10), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  data_le₂ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_neg (by norm_num : (-39 / 10 : ℝ) < 0)]
    norm_num

/-- The potential in the variable `s = r² / a²`. -/
noncomputable def W [Pot] (s : ℝ) : ℝ := Pot.A * (s ^ 6)⁻¹ - 2 * Pot.B * (s ^ 3)⁻¹

/-- Derivative of `W`. -/
noncomputable def W' [Pot] (s : ℝ) : ℝ :=
  Pot.A * (-6 * (s ^ 7)⁻¹) - 2 * Pot.B * (-3 * (s ^ 4)⁻¹)

/-- `W` for the `(12,6)` potential. -/
lemma W_eq (s : ℝ) : W s = (aLJ ^ 12)⁻¹ * (s ^ 6)⁻¹ - 2 * (aLJ ^ 6)⁻¹ * (s ^ 3)⁻¹ := rfl

lemma W'_eq (s : ℝ) :
    W' s = (aLJ ^ 12)⁻¹ * (-6 * (s ^ 7)⁻¹) - 2 * (aLJ ^ 6)⁻¹ * (-3 * (s ^ 4)⁻¹) := rfl

lemma hasDerivAt_W [Pot] {s : ℝ} (hs : s ≠ 0) : HasDerivAt W (W' s) s := by
  have h6 : HasDerivAt (fun s : ℝ => (s ^ 6)⁻¹) (-6 * (s ^ 7)⁻¹) s := by
    have h := (hasDerivAt_pow 6 s).inv (pow_ne_zero 6 hs)
    refine h.congr_deriv ?_
    push_cast
    field_simp
  have h3 : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-3 * (s ^ 4)⁻¹) s := by
    have h := (hasDerivAt_pow 3 s).inv (pow_ne_zero 3 hs)
    refine h.congr_deriv ?_
    push_cast
    field_simp
  exact (h6.const_mul _).sub (h3.const_mul _)

lemma V_eq_W {r s : ℝ} (hr : r ^ 2 = aLJ ^ 2 * s) : V r = W s := by
  have h12 : r ^ 12 = aLJ ^ 12 * s ^ 6 := by
    calc r ^ 12 = (r ^ 2) ^ 6 := by ring
      _ = _ := by rw [hr]; ring
  have h6 : r ^ 6 = aLJ ^ 6 * s ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ = _ := by rw [hr]; ring
  rw [W_eq]
  unfold V
  rw [h12, h6, mul_inv, mul_inv]
  ring

lemma V_norm_triPoint (p : ℤ × ℤ) : V ‖triPoint aLJ p‖ = W (hexNat p) :=
  V_eq_W (norm_triPoint_sq aLJ p)

lemma summable_W [Pot] : Summable (fun p : NZ => W (hexNat p.1)) := by
  have h6 := summable_hex_inv_pow (k := 6) (by norm_num)
  have h3 := summable_hex_inv_pow (k := 3) (by norm_num)
  exact (h6.mul_left _).sub (h3.mul_left _)

lemma eTri_eq : eTri = (1 / 2) * ∑' p : NZ, W (hexNat p.1) := by
  unfold eTri
  exact congrArg _ (tsum_congr fun p => V_norm_triPoint p.1)

lemma W_nat_neg {n : ℕ} (hn : 1 ≤ n) : W n < 0 := by
  have ha := half_lt_aLJ_pow_six
  have h6 : 0 < aLJ ^ 6 := pow_pos aLJ_pos 6
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hfac : W n = (aLJ ^ 6 * (n : ℝ) ^ 3)⁻¹ * ((aLJ ^ 6 * (n : ℝ) ^ 3)⁻¹ - 2) := by
    have hm : (n : ℝ) ≠ 0 := hn0.ne'
    rw [W_eq]
    rw [show aLJ ^ 12 = (aLJ ^ 6) ^ 2 by ring, show (n : ℝ) ^ 6 = ((n : ℝ) ^ 3) ^ 2 by ring]
    generalize hx : aLJ ^ 6 = x
    rw [hx] at h6
    generalize (n : ℝ) ^ 3 = m at hn3 ⊢
    have h1 : x ≠ 0 := h6.ne'
    have h2 : m ≠ 0 := by positivity
    field_simp
  have hprod : 1 / 2 < aLJ ^ 6 * (n : ℝ) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hn3 h6.le]
  have hpos : 0 < aLJ ^ 6 * (n : ℝ) ^ 3 := by positivity
  have hlt : (aLJ ^ 6 * (n : ℝ) ^ 3)⁻¹ < 2 := by
    rw [inv_lt_comm₀ hpos two_pos]
    linarith
  rw [hfac]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) (by linarith)

lemma eTri_neg : eTri < 0 := by
  rw [eTri_eq]
  have hne : ((1, 0) : ℤ × ℤ) ≠ 0 := by decide
  have h : ∑' p : NZ, W (hexNat p.1) < 0 := by
    have hneg := summable_W.neg
    have hpos : 0 < ∑' p : NZ, -W (hexNat p.1) :=
      hneg.tsum_pos (fun p => by
        have := W_nat_neg (OAI.SharpPlanar.hexNat_pos p.2)
        linarith) ⟨(1, 0), hne⟩ (by
        have := W_nat_neg (OAI.SharpPlanar.hexNat_pos hne)
        linarith)
    rw [tsum_neg] at hpos
    linarith
  linarith

/-- Stationarity of the lattice energy at the optimal spacing. -/
lemma tsum_hexNat_W' : ∑' p : NZ, (hexNat p.1 : ℝ) * W' (hexNat p.1) = 0 := by
  have h6 := summable_hex_inv_pow (k := 6) (by norm_num)
  have h3 := summable_hex_inv_pow (k := 3) (by norm_num)
  have he : ∀ p : NZ, (hexNat p.1 : ℝ) * W' (hexNat p.1) =
      (-6 * (aLJ ^ 12)⁻¹) * ((hexNat p.1 : ℝ) ^ 6)⁻¹ +
        (6 * (aLJ ^ 6)⁻¹) * ((hexNat p.1 : ℝ) ^ 3)⁻¹ := by
    intro p
    have h0 : (hexNat p.1 : ℝ) ≠ 0 := by
      have := one_le_hexNat p
      positivity
    rw [W'_eq]
    field_simp
    ring
  rw [tsum_congr he, (h6.mul_left _).tsum_add (h3.mul_left _), tsum_mul_left, tsum_mul_left,
    ← zetaA2_twelve, ← zetaA2_six]
  have ha6 : aLJ ^ 6 = zetaA2 12 / zetaA2 6 := aLJ_pow_six
  have ha12 : aLJ ^ 12 = (zetaA2 12 / zetaA2 6) ^ 2 := by
    rw [← ha6]; ring
  rw [ha12, ha6]
  have h12 := zetaA2_twelve_pos.ne'
  have h6' := zetaA2_six_pos.ne'
  field_simp
  ring

end LJ
