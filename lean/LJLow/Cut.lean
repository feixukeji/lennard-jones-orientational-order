import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-!
# A smooth partition of unity on the line

`qc` is supported in `[-1, 1]`, the squares of its integer translates add up to one, and `qc` vanishes to second order at `±1`.
So the product `qc a * qc b` differs from `qc ((a + b) / 2) ^ 2` by terms of second order which contain a factor `qc`.
-/

open Real Set

namespace LJ.Low

/-- `cos² (π z / 2)` on `[-1, 1]`, extended by zero. -/
noncomputable def qs (z : ℝ) : ℝ := (1 + cos (π * max (-1) (min z 1))) / 2

/-- The cutoff function. -/
noncomputable def qc (z : ℝ) : ℝ := sin (π / 2 * qs z)

lemma qs_nonneg (z : ℝ) : 0 ≤ qs z := by unfold qs; linarith [neg_one_le_cos (π * max (-1) (min z 1))]
lemma qs_le_one (z : ℝ) : qs z ≤ 1 := by unfold qs; linarith [cos_le_one (π * max (-1) (min z 1))]

lemma qs_of_mem {z : ℝ} (h : |z| ≤ 1) : qs z = (1 + cos (π * z)) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold qs; rw [min_eq_left h2, max_eq_right h1]

lemma qs_of_not {z : ℝ} (h : 1 ≤ |z|) : qs z = 0 := by
  unfold qs
  rcases le_abs.mp h with h | h
  · rw [min_eq_right h, max_eq_right (by norm_num), mul_one, cos_pi]; norm_num
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), mul_neg_one, cos_neg, cos_pi]; norm_num

lemma ang_mem (z : ℝ) : 0 ≤ π / 2 * qs z ∧ π / 2 * qs z ≤ π / 2 :=
  ⟨mul_nonneg (by positivity) (qs_nonneg z), mul_le_of_le_one_right (by positivity) (qs_le_one z)⟩

lemma qq_nonneg (z : ℝ) : 0 ≤ qc z := sin_nonneg_of_nonneg_of_le_pi (ang_mem z).1 (by linarith [(ang_mem z).2, pi_pos])
lemma qq_le_one (z : ℝ) : qc z ≤ 1 := sin_le_one _
lemma qq_of_not {z : ℝ} (h : 1 ≤ |z|) : qc z = 0 := by unfold qc; rw [qs_of_not h, mul_zero, sin_zero]
lemma abs_lt_of_qq {z : ℝ} (h : qc z ≠ 0) : |z| < 1 := by by_contra hc; exact h (qq_of_not (not_lt.mp hc))

lemma continuous_qq : Continuous qc := by unfold qc qs; fun_prop

lemma qs_le_qq (z : ℝ) : qs z ≤ qc z := by
  have := mul_le_sin (ang_mem z).1 (ang_mem z).2
  rwa [← mul_assoc, show 2 / π * (π / 2) = 1 by field_simp, one_mul] at this

lemma qq_le_qs (z : ℝ) : qc z ≤ 2 * qs z := by
  have h1 := sin_le (ang_mem z).1
  have h2 := mul_le_mul_of_nonneg_right (show π / 2 ≤ 2 by linarith [pi_lt_four]) (qs_nonneg z)
  exact h1.trans h2

/-! ### The partition of unity -/

lemma qq_add {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : qc z ^ 2 + qc (z - 1) ^ 2 = 1 := by
  have e1 := qs_of_mem (show |z| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  have e2 := qs_of_mem (show |z - 1| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  have e3 : cos (π * (z - 1)) = -cos (π * z) := by rw [mul_sub, mul_one, cos_sub_pi]
  have e4 : π / 2 * qs (z - 1) = π / 2 - π / 2 * qs z := by rw [e1, e2, e3]; ring
  unfold qc
  rw [e4, sin_pi_div_two_sub, sin_sq_add_cos_sq]

lemma sum_qq (F : Finset ℤ) (z : ℝ) (hF : ∀ k : ℤ, |z - k| < 1 → k ∈ F) : ∑ k ∈ F, qc (z - k) ^ 2 = 1 := by
  have h1 : ∑ k ∈ F, qc (z - k) ^ 2 = ∑ k ∈ ({⌊z⌋, ⌊z⌋ + 1} : Finset ℤ), qc (z - k) ^ 2 := by
    have hz : ∀ k : ℤ, k ∉ ({⌊z⌋, ⌊z⌋ + 1} : Finset ℤ) → 1 ≤ |z - k| := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_contra hc
      obtain ⟨h1, h2⟩ := abs_lt.mp (not_le.mp hc)
      have h3 : k < ⌊z⌋ + 2 := by have := Int.lt_floor_add_one z; exact_mod_cast (show (k : ℝ) < ⌊z⌋ + 2 by linarith)
      have h4 : ⌊z⌋ < k + 1 := by have := Int.floor_le z; exact_mod_cast (show (⌊z⌋ : ℝ) < k + 1 by linarith)
      omega
    have e1 : ∑ k ∈ F ∪ {⌊z⌋, ⌊z⌋ + 1}, qc (z - k) ^ 2 = ∑ k ∈ F, qc (z - k) ^ 2 :=
      (Finset.sum_subset Finset.subset_union_left fun k _ hk => by
        rw [qq_of_not (by by_contra hc; exact hk (hF k (not_le.mp hc)))]; ring).symm
    have e2 : ∑ k ∈ F ∪ {⌊z⌋, ⌊z⌋ + 1}, qc (z - k) ^ 2 = ∑ k ∈ ({⌊z⌋, ⌊z⌋ + 1} : Finset ℤ), qc (z - k) ^ 2 :=
      (Finset.sum_subset Finset.subset_union_right fun k _ hk => by rw [qq_of_not (hz k hk)]; ring).symm
    rw [← e1, e2]
  rw [h1, Finset.sum_pair (by omega)]
  have := qq_add (z := z - ⌊z⌋) (by linarith [Int.floor_le z]) (by linarith [Int.lt_floor_add_one z])
  push_cast
  rwa [← sub_sub]

lemma card_near (F : Finset ℤ) (z : ℝ) : ((F.filter fun k : ℤ => |z - k| ≤ 1).card : ℝ) ≤ 3 := by
  have h1 : F.filter (fun k : ℤ => |z - k| ≤ 1) ⊆ Finset.Icc (⌈z⌉ - 1) (⌈z⌉ + 1) := fun k hk => by
    obtain ⟨h1, h2⟩ := abs_le.mp (Finset.mem_filter.mp hk).2
    have h3 : k < ⌈z⌉ + 1 + 1 := by have := Int.le_ceil z; exact_mod_cast (show (k : ℝ) < ⌈z⌉ + 1 + 1 by linarith)
    have h4 : ⌈z⌉ < k + 1 + 1 := by have := Int.ceil_lt_add_one z; exact_mod_cast (show (⌈z⌉ : ℝ) < k + 1 + 1 by linarith)
    rw [Finset.mem_Icc]; omega
  have h2 := Finset.card_le_card h1
  rw [Int.card_Icc] at h2
  exact_mod_cast h2.trans (by omega)

/-! ### The second difference -/

lemma abs_cos_sub (x y : ℝ) : |cos x - cos y| ≤ |x - y| := by
  rw [cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 := abs_sin_le_one ((x + y) / 2)
  have h2 : |sin ((x - y) / 2)| ≤ |(x - y) / 2| := abs_sin_le_abs
  rw [abs_div, abs_two] at h2
  nlinarith [abs_nonneg (sin ((x + y) / 2)), abs_nonneg (sin ((x - y) / 2))]

lemma abs_sin_sub (x y : ℝ) : |sin x - sin y| ≤ |x - y| := by
  have := abs_cos_sub (π / 2 - x) (π / 2 - y)
  rw [cos_pi_div_two_sub, cos_pi_div_two_sub] at this
  rwa [show π / 2 - x - (π / 2 - y) = y - x by ring, abs_sub_comm y x] at this

lemma one_sub_cos_le (x : ℝ) : 1 - cos x ≤ x ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := x)]

set_option maxHeartbeats 1000000 in
lemma qq_cut {a b c δ η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha : |a - c| ≤ δ) (hb : |b - c| ≤ δ)
    (hab : |a + b - 2 * c| ≤ η) :
    qc c ^ 2 ≤ qc a * qc b + 60 * (qc c * (δ ^ 2 + η) + (δ ^ 2 + η) ^ 2) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans ha
  have hπ0 := pi_pos
  have hπ : π < 3.15 := pi_lt_d2
  have hπ2 : π ^ 2 ≤ 9.95 := by nlinarith
  have q0 := qq_nonneg c
  rcases le_or_gt 1 |c| with hc | hc
  · rw [qq_of_not hc]
    have := mul_nonneg (qq_nonneg a) (qq_nonneg b)
    have : 0 ≤ (δ ^ 2 + η) ^ 2 := sq_nonneg _
    nlinarith
  -- a point outside the support
  have out : ∀ e : ℝ, |e - c| ≤ δ → 1 ≤ |e| → qc c ^ 2 ≤ 60 * (qc c * (δ ^ 2 + η) + (δ ^ 2 + η) ^ 2) := fun e he h1 => by
    have h2 : 1 - |c| ≤ δ := by
      have := abs_sub_abs_le_abs_sub e c
      linarith
    have h3 : qs c ≤ (π * δ) ^ 2 / 4 := by
      rw [qs_of_mem hc.le, ← cos_abs, abs_mul, abs_of_pos hπ0]
      have h4 : cos (π * |c|) = -cos (π * (1 - |c|)) := by
        rw [show π * |c| = π - π * (1 - |c|) by ring, cos_pi_sub]
      have h5 := one_sub_cos_le (π * (1 - |c|))
      have h6 : (π * (1 - |c|)) ^ 2 ≤ (π * δ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hπ0.le (by linarith)) (mul_le_mul_of_nonneg_left h2 hπ0.le) 2
      rw [h4]; linarith
    have h4 : qc c ≤ 5 * δ ^ 2 := by
      have := qq_le_qs c
      have h5 : (π * δ) ^ 2 ≤ 9.95 * δ ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hπ2 (sq_nonneg _)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 q0
    have h6 : 0 ≤ qc c * η := mul_nonneg q0 hη0
    have h7 : 0 ≤ qc c * δ ^ 2 := mul_nonneg q0 (sq_nonneg _)
    nlinarith [sq_nonneg (δ ^ 2 + η)]
  rcases le_or_gt 1 |a| with ha1 | ha1
  · rw [qq_of_not ha1, zero_mul, zero_add]; exact out a ha ha1
  rcases le_or_gt 1 |b| with hb1 | hb1
  · rw [qq_of_not hb1, mul_zero, zero_add]; exact out b hb hb1
  have ea := qs_of_mem ha1.le
  have eb := qs_of_mem hb1.le
  have ec := qs_of_mem hc.le
  have hdab : |a - b| ≤ 2 * δ := by
    have := abs_sub_le a c b
    rw [abs_sub_comm c b] at this; linarith
  -- the difference of the angles
  have h1 : (qs a - qs b) ^ 2 ≤ (8 * qc c + 5 * η ^ 2) * (9.95 * δ ^ 2) := by
    have e : qs a - qs b = -(sin (π * (a + b) / 2) * sin (π * (a - b) / 2)) := by
      rw [ea, eb, show (1 + cos (π * a)) / 2 - (1 + cos (π * b)) / 2 = (cos (π * a) - cos (π * b)) / 2 by ring, cos_sub_cos,
        show (π * a + π * b) / 2 = π * (a + b) / 2 by ring, show (π * a - π * b) / 2 = π * (a - b) / 2 by ring]
      ring
    have g1 : sin (π * (a - b) / 2) ^ 2 ≤ 9.95 * δ ^ 2 := by
      have k1 : |sin (π * (a - b) / 2)| ≤ π * δ := by
        refine (abs_sin_le_abs).trans ?_
        rw [abs_div, abs_mul, abs_of_pos hπ0, abs_two]
        have := mul_le_mul_of_nonneg_left hdab hπ0.le
        linarith
      have k2 := pow_le_pow_left₀ (abs_nonneg _) k1 2
      rw [sq_abs, mul_pow] at k2
      exact k2.trans (mul_le_mul_of_nonneg_right hπ2 (sq_nonneg _))
    have g2 : sin (π * (a + b) / 2) ^ 2 ≤ 8 * qc c + 5 * η ^ 2 := by
      have k1 : |sin (π * (a + b) / 2) - sin (π * c)| ≤ π * η / 2 := by
        refine (abs_sin_sub _ _).trans ?_
        rw [show π * (a + b) / 2 - π * c = π * (a + b - 2 * c) / 2 by ring, abs_div, abs_mul, abs_of_pos hπ0, abs_two]
        have := mul_le_mul_of_nonneg_left hab hπ0.le
        linarith
      have k2 := pow_le_pow_left₀ (abs_nonneg _) k1 2
      rw [sq_abs] at k2
      have k3 : (π * η / 2) ^ 2 ≤ 9.95 / 4 * η ^ 2 := by
        rw [show (π * η / 2) ^ 2 = π ^ 2 / 4 * η ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have k4 : sin (π * c) ^ 2 ≤ 4 * qs c := by
        rw [ec, sin_sq]
        nlinarith [neg_one_le_cos (π * c), cos_le_one (π * c)]
      have k5 := qs_le_qq c
      nlinarith [sq_nonneg (sin (π * (a + b) / 2) - 2 * sin (π * c))]
    rw [e, neg_sq, mul_pow]
    exact mul_le_mul g2 g1 (sq_nonneg _) (by positivity)
  have h2 : |qs a + qs b - 2 * qs c| ≤ 1.6 * η + 5 * δ ^ 2 := by
    have e : qs a + qs b - 2 * qs c = (cos (π * (a + b) / 2) - cos (π * c)) * cos (π * (a - b) / 2) -
        cos (π * c) * (1 - cos (π * (a - b) / 2)) := by
      rw [ea, eb, ec, show (1 + cos (π * a)) / 2 + (1 + cos (π * b)) / 2 - 2 * ((1 + cos (π * c)) / 2) =
        (cos (π * a) + cos (π * b)) / 2 - cos (π * c) by ring, cos_add_cos,
        show (π * a + π * b) / 2 = π * (a + b) / 2 by ring, show (π * a - π * b) / 2 = π * (a - b) / 2 by ring]
      ring
    have g1 : |cos (π * (a + b) / 2) - cos (π * c)| ≤ 1.6 * η := by
      refine (abs_cos_sub _ _).trans ?_
      rw [show π * (a + b) / 2 - π * c = π * (a + b - 2 * c) / 2 by ring, abs_div, abs_mul, abs_of_pos hπ0, abs_two]
      have k1 := mul_le_mul_of_nonneg_left hab hπ0.le
      have k2 := mul_le_mul_of_nonneg_right hπ.le hη0
      linarith
    have g2 : 1 - cos (π * (a - b) / 2) ≤ 5 * δ ^ 2 := by
      refine (one_sub_cos_le _).trans ?_
      have k1 : (a - b) ^ 2 ≤ (2 * δ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdab 2
      have k2 := mul_le_mul hπ2 k1 (sq_nonneg _) (by norm_num)
      calc (π * (a - b) / 2) ^ 2 / 2 = π ^ 2 * (a - b) ^ 2 / 8 := by ring
        _ ≤ 5 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    have g3 : 0 ≤ 1 - cos (π * (a - b) / 2) := by linarith [cos_le_one (π * (a - b) / 2)]
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans g1
    · rw [abs_mul, abs_of_nonneg g3]
      exact (mul_le_of_le_one_left g3 (abs_cos_le_one _)).trans g2
  -- the product formula
  set A := π / 2 * qs a with hA
  set B := π / 2 * qs b with hB
  set C := π / 2 * qs c with hC
  have e1 : qc a * qc b = (cos (A - B) - cos (A + B)) / 2 := by
    unfold qc; rw [cos_sub, cos_add]; ring
  have e2 : qc c ^ 2 = (1 - cos (2 * C)) / 2 := by
    unfold qc; rw [cos_two_mul, sin_sq]; ring
  have hAB : (A - B) ^ 2 ≤ 2.5 * ((8 * qc c + 5 * η ^ 2) * (9.95 * δ ^ 2)) := by
    rw [hA, hB, show (π / 2 * qs a - π / 2 * qs b) ^ 2 = π ^ 2 / 4 * (qs a - qs b) ^ 2 by ring]
    exact mul_le_mul (by linarith) h1 (sq_nonneg _) (by norm_num)
  obtain ⟨H, hH⟩ : ∃ H, H = A + B - 2 * C := ⟨_, rfl⟩
  have hH1 : |H| ≤ 8 * (δ ^ 2 + η) := by
    rw [hH, hA, hB, hC, show π / 2 * qs a + π / 2 * qs b - 2 * (π / 2 * qs c) = π / 2 * (qs a + qs b - 2 * qs c) by ring,
      abs_mul, abs_of_pos (by positivity)]
    have k1 := mul_le_mul (show π / 2 ≤ 1.575 by linarith) h2 (abs_nonneg _) (by norm_num)
    nlinarith [sq_nonneg δ]
  have g1 : cos (A + B) - cos (2 * C) ≤ H ^ 2 / 2 + 2 * qc c * |H| := by
    have k0 : A + B = 2 * C + H := by rw [hH]; ring
    rw [k0, cos_add]
    have k1 := one_sub_cos_le H
    have k2 : 0 ≤ 1 - cos H := by linarith [cos_le_one H]
    have k3 : -(cos (2 * C) * (1 - cos H)) ≤ 1 - cos H := by nlinarith [neg_one_le_cos (2 * C)]
    have k4 : |sin (2 * C)| ≤ 2 * qc c := by
      rw [sin_two_mul, abs_mul, abs_mul, abs_two]
      have : |sin C| = qc c := abs_of_nonneg q0
      rw [this]
      exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
    have k5 : -(sin (2 * C) * sin H) ≤ 2 * qc c * |H| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul k4 abs_sin_le_abs (abs_nonneg _) (by linarith)
    nlinarith
  have g2 := one_sub_cos_le (A - B)
  have g3 : H ^ 2 ≤ 64 * (δ ^ 2 + η) ^ 2 := by
    rw [← sq_abs]
    calc |H| ^ 2 ≤ (8 * (δ ^ 2 + η)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hH1 2
      _ = _ := by ring
  have g4 := mul_le_mul_of_nonneg_left hH1 q0
  have g5 : η ^ 2 * δ ^ 2 ≤ (δ ^ 2 + η) ^ 2 := by
    have k1 : η ^ 2 * δ ^ 2 ≤ η * δ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg δ, mul_nonneg hη0 (sq_nonneg δ), sq_nonneg (δ ^ 2), sq_nonneg η]
  have g6 : 0 ≤ qc c * η := mul_nonneg q0 hη0
  have g7 : 0 ≤ qc c * δ ^ 2 := mul_nonneg q0 (sq_nonneg _)
  have g8 : 0 ≤ (δ ^ 2 + η) ^ 2 := sq_nonneg _
  rw [e1, e2]
  have key : (1 - cos (2 * C)) / 2 - (cos (A - B) - cos (A + B)) / 2 ≤ (A - B) ^ 2 / 4 + H ^ 2 / 4 + qc c * |H| := by linarith
  have k2 : (A - B) ^ 2 / 4 ≤ 50 * (qc c * δ ^ 2) + 32 * (η ^ 2 * δ ^ 2) := by
    have e3 : 2.5 * ((8 * qc c + 5 * η ^ 2) * (9.95 * δ ^ 2)) = 199 * (qc c * δ ^ 2) + 124.375 * (η ^ 2 * δ ^ 2) := by ring
    have e4 : 0 ≤ η ^ 2 * δ ^ 2 := by positivity
    linarith
  have k3 : 60 * (qc c * (δ ^ 2 + η) + (δ ^ 2 + η) ^ 2) = 60 * (qc c * δ ^ 2) + 60 * (qc c * η) + 60 * (δ ^ 2 + η) ^ 2 := by ring
  rw [k3]
  have k4 : qc c * |H| ≤ 8 * (qc c * δ ^ 2) + 8 * (qc c * η) := by linarith
  linarith

end LJ.Low