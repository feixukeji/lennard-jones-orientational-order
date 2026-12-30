import LJ.Num.FixSound
import LJCheck.Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Jets

A jet is the family `F k = f^(k) / k!` on `(0, ∞)`.  Taylor's theorem with a remainder bound and
the two positivity criteria used by the cell checkers.
-/

open Set

namespace LJCheck

/-- `F k` is the `k`-th normalised derivative of `F 0` on the positive half line. -/
def IsJet (F : ℕ → ℝ → ℝ) : Prop := ∀ k x, 0 < x → HasDerivAt (F k) ((k + 1) * F (k + 1) x) x

namespace IsJet

variable {F G : ℕ → ℝ → ℝ}

lemma add (hF : IsJet F) (hG : IsJet G) : IsJet (fun k x => F k x + G k x) := by
  intro k x hx
  have := (hF k x hx).add (hG k x hx)
  exact this.congr_deriv (by ring)

lemma sub (hF : IsJet F) (hG : IsJet G) : IsJet (fun k x => F k x - G k x) := by
  intro k x hx
  have := (hF k x hx).sub (hG k x hx)
  exact this.congr_deriv (by ring)

lemma const_mul (a : ℝ) (hF : IsJet F) : IsJet (fun k x => a * F k x) := by
  intro k x hx
  have := (hF k x hx).const_mul a
  exact this.congr_deriv (by ring)

lemma mul (hF : IsJet F) (hG : IsJet G) :
    IsJet (fun k x => ∑ j ∈ Finset.range (k + 1), F j x * G (k - j) x) := by
  intro k x hx
  have h : HasDerivAt (fun y => ∑ j ∈ Finset.range (k + 1), F j y * G (k - j) y)
      (∑ j ∈ Finset.range (k + 1), (((j : ℝ) + 1) * F (j + 1) x * G (k - j) x +
        F j x * (((k - j : ℕ) : ℝ) + 1) * G (k - j + 1) x)) x := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have := (hF j x hx).mul (hG (k - j) x hx)
    exact this.congr_deriv (by ring)
  refine h.congr_deriv ?_
  set a : ℕ → ℝ := fun j => F j x * G (k + 1 - j) x with ha
  have h1 : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * F (j + 1) x * G (k - j) x =
      ∑ j ∈ Finset.range (k + 2), (j : ℝ) * a j := by
    rw [Finset.sum_range_succ' (fun j => (j : ℝ) * a j) (k + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; dsimp only
    rw [show k + 1 - (j + 1) = k - j by omega]; push_cast; ring
  have h2 : ∑ j ∈ Finset.range (k + 1), F j x * (((k - j : ℕ) : ℝ) + 1) * G (k - j + 1) x =
      ∑ j ∈ Finset.range (k + 2), (((k + 1 : ℕ) : ℝ) - j) * a j := by
    rw [Finset.sum_range_succ (fun j => (((k + 1 : ℕ) : ℝ) - j) * a j) (k + 1)]
    rw [sub_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ha]; dsimp only
    rw [show k + 1 - j = k - j + 1 by omega]
    push_cast [hj']; ring
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha]; push_cast; ring

/-- The jet of the derivative. -/
lemma shift (hF : IsJet F) : IsJet (fun k x => (k + 1) * F (k + 1) x) := by
  intro k x hx
  have := (hF (k + 1) x hx).const_mul ((k : ℝ) + 1)
  exact this.congr_deriv (by push_cast; ring)

end IsJet

lemma bound_from_deriv {f f' : ℝ → ℝ} {B : ℝ} {n : ℕ} (h0 : f 0 = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ (n + 1) * B * t ^ n) :
    ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ B * t ^ (n + 1) := by
  intro t ht
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := f')
    (a := 0) (b := 1) (B := fun t => B * t ^ (n + 1)) (B' := fun t => (n + 1) * B * t ^ n)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [h0])
    (fun s => by
      have := (hasDerivAt_pow (n + 1) s).const_mul B
      refine this.congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; ring)
    (fun s hs => by simpa only [Real.norm_eq_abs] using hb s (Ico_subset_Icc_self hs))
  simpa only [Real.norm_eq_abs] using h ht

/-- Taylor's theorem with a remainder bound, in the scaled variable `x = c + ρσ`. -/
theorem taylor_bound {F : ℕ → ℝ → ℝ} (hF : IsJet F) {c ρ B : ℝ} (hρ : 0 < ρ) (hc : ρ < c)
    (K : ℕ) (hB : ∀ x ∈ Icc (c - ρ) (c + ρ), |F K x| * ρ ^ K ≤ B) {σ : ℝ} (hσ : |σ| ≤ 1) :
    |F 0 (c + ρ * σ) - ∑ k ∈ Finset.range K, F k c * ρ ^ k * σ ^ k| ≤ B * |σ| ^ K := by
  induction K generalizing F B σ with
  | zero =>
    have hx : c + ρ * σ ∈ Icc (c - ρ) (c + ρ) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hσ
      constructor <;> nlinarith
    simpa using hB _ hx
  | succ K ih =>
    set G : ℕ → ℝ → ℝ := fun k x => (k + 1) * F (k + 1) x with hG
    set B' : ℝ := (K + 1) * B / ρ with hB'
    have hGB : ∀ x ∈ Icc (c - ρ) (c + ρ), |G K x| * ρ ^ K ≤ B' := by
      intro x hx
      have h := hB x hx
      rw [hB', hG]
      dsimp only
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1), le_div_iff₀ hρ,
        mul_assoc, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hIH : ∀ τ : ℝ, |τ| ≤ 1 →
        |G 0 (c + ρ * τ) - ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k| ≤ B' * |τ| ^ K :=
      fun τ hτ => ih hF.shift hGB hτ
    set R : ℝ → ℝ := fun τ => F 0 (c + ρ * τ) -
      ∑ k ∈ Finset.range (K + 1), F k c * ρ ^ k * τ ^ k with hR
    have hR0 : R 0 = 0 := by
      rw [hR]; dsimp only
      rw [Finset.sum_range_succ']
      simp
    have hRd : ∀ τ : ℝ, |τ| ≤ 1 → HasDerivAt R
        (ρ * (G 0 (c + ρ * τ) - ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k)) τ := by
      intro τ hτ
      obtain ⟨h1, h2⟩ := abs_le.mp hτ
      have hpos : 0 < c + ρ * τ := by nlinarith
      have hA : HasDerivAt (fun τ => F 0 (c + ρ * τ)) (((0 : ℕ) + 1) * F 1 (c + ρ * τ) * ρ) τ := by
        have hin : HasDerivAt (fun τ => c + ρ * τ) ρ τ := by
          have := ((hasDerivAt_id τ).const_mul ρ).const_add c
          simpa using this
        exact (hF 0 _ hpos).comp τ hin
      have hS : HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), F k c * ρ ^ k * τ ^ k)
          (∑ k ∈ Finset.range (K + 1), F k c * ρ ^ k * ((k : ℝ) * τ ^ (k - 1))) τ :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k τ).const_mul _
      refine (hA.sub hS).congr_deriv ?_
      rw [Finset.sum_range_succ' (fun k => F k c * ρ ^ k * ((k : ℝ) * τ ^ (k - 1))) K]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel]
      have e : ∑ k ∈ Finset.range K, F (k + 1) c * ρ ^ (k + 1) * (((k : ℝ) + 1) * τ ^ k) =
          ρ * ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hG]; dsimp only; rw [pow_succ]; ring
      rw [e, hG]
      simp only [Nat.cast_zero, zero_add, one_mul]
      ring
    have hRb : ∀ τ : ℝ, |τ| ≤ 1 →
        |ρ * (G 0 (c + ρ * τ) - ∑ k ∈ Finset.range K, G k c * ρ ^ k * τ ^ k)| ≤
          (K + 1) * B * |τ| ^ K := by
      intro τ hτ
      rw [abs_mul, abs_of_pos hρ]
      refine (mul_le_mul_of_nonneg_left (hIH τ hτ) hρ.le).trans (le_of_eq ?_)
      rw [hB']; field_simp
    change |R σ| ≤ B * |σ| ^ (K + 1)
    rcases le_total 0 σ with hs | hs
    · have h1 : σ ≤ 1 := (le_abs_self σ).trans hσ
      have habs : ∀ t ∈ Icc (0 : ℝ) 1, |t| = t := fun t ht => abs_of_nonneg ht.1
      have h := bound_from_deriv (f := R) (B := B) (n := K) hR0
        (fun t ht => hRd t (by rw [habs t ht]; exact ht.2))
        (fun t ht => by
          have := hRb t (by rw [habs t ht]; exact ht.2)
          rwa [habs t ht] at this) σ ⟨hs, h1⟩
      rwa [abs_of_nonneg hs]
    · have h1 : -σ ≤ 1 := (neg_le_abs σ).trans hσ
      have habs : ∀ t ∈ Icc (0 : ℝ) 1, |-t| = t := fun t ht => by
        rw [abs_neg, abs_of_nonneg ht.1]
      have h := bound_from_deriv (f := fun t => R (-t)) (B := B) (n := K) (by simpa using hR0)
        (f' := fun t => -(ρ * (G 0 (c + ρ * -t) -
          ∑ k ∈ Finset.range K, G k c * ρ ^ k * (-t) ^ k)))
        (fun t ht => by
          have h2 := (hRd (-t) (by rw [habs t ht]; exact ht.2)).comp t (hasDerivAt_neg t)
          exact h2.congr_deriv (by ring))
        (fun t ht => by
          have := hRb (-t) (by rw [habs t ht]; exact ht.2)
          rw [abs_neg]
          rwa [habs t ht] at this) (-σ) ⟨by linarith, h1⟩
      rw [neg_neg] at h
      rwa [abs_of_nonpos hs]

/-! ### Positivity criteria -/

/-- The data of a cell check: `a k` encloses a reference value within `err k` of the `k`-th
scaled Taylor coefficient. -/
structure CellData (F : ℕ → ℝ → ℝ) (c ρ : ℝ) (a : Array RB) (err : Array ℤ) (B : ℤ) (K : ℕ) :
    Prop where
  coeff : ∀ k < K, ∃ α : ℝ, (aget a k).Mem α ∧
    |F k c * ρ ^ k - α| * 2 ^ 80 ≤ ((aget err k : ℤ) : ℝ)
  rem : ∀ x ∈ Icc (c - ρ) (c + ρ), |F K x| * ρ ^ K * 2 ^ 80 ≤ (B : ℝ)

lemma CellData.abs_coeff_le {F : ℕ → ℝ → ℝ} {c ρ : ℝ} {a err B K}
    (h : CellData F c ρ a err B K) {k : ℕ} (hk : k < K) :
    |F k c * ρ ^ k| * 2 ^ 80 ≤ (((aget a k).absHi + aget err k : ℤ) : ℝ) := by
  obtain ⟨α, hα, herr⟩ := h.coeff k hk
  have h1 := RB.abs_le_absHi hα
  have h2 : |F k c * ρ ^ k| ≤ |α| + |F k c * ρ ^ k - α| := by
    have := abs_add_le α (F k c * ρ ^ k - α)
    rwa [add_sub_cancel] at this
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
  rw [add_mul] at h3
  push_cast
  linarith

lemma CellData.lo_coeff {F : ℕ → ℝ → ℝ} {c ρ : ℝ} {a err B K}
    (h : CellData F c ρ a err B K) {k : ℕ} (hk : k < K) :
    ((((aget a k).lo - aget err k : ℤ)) : ℝ) ≤ F k c * ρ ^ k * 2 ^ 80 := by
  obtain ⟨α, hα, herr⟩ := h.coeff k hk
  have h1 := RB.lo_le hα
  have h2 := (abs_le.mp (show |(F k c * ρ ^ k - α) * 2 ^ 80| ≤ ((aget err k : ℤ) : ℝ) by
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)])).1
  rw [sub_mul] at h2
  push_cast
  linarith

theorem pos_of_lbVal {F : ℕ → ℝ → ℝ} (hF : IsJet F) {c ρ : ℝ} (hρ : 0 < ρ) (hc : ρ < c)
    {a err B K} (hK : 0 < K) (h : CellData F c ρ a err B K) (hlb : 0 < lbVal a err B K)
    {x : ℝ} (hx : x ∈ Icc (c - ρ) (c + ρ)) : 0 < F 0 x := by
  set σ := (x - c) / ρ with hσd
  have hxσ : x = c + ρ * σ := by rw [hσd, mul_div_cancel₀ _ hρ.ne']; ring
  have hσ : |σ| ≤ 1 := by
    rw [hσd, abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hB : ∀ y ∈ Icc (c - ρ) (c + ρ), |F K y| * ρ ^ K ≤ (B : ℝ) / 2 ^ 80 := by
    intro y hy
    rw [le_div_iff₀ (by positivity)]
    exact h.rem y hy
  have hT := taylor_bound hF hρ hc K hB hσ
  have hB0 : (0 : ℝ) ≤ (B : ℝ) / 2 ^ 80 :=
    (mul_nonneg (abs_nonneg _) (pow_nonneg hρ.le _)).trans (hB c ⟨by linarith, by linarith⟩)
  have hT' := (abs_le.mp (hT.trans (mul_le_of_le_one_right hB0
    (pow_le_one₀ (abs_nonneg _) hσ)))).1
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  rw [Finset.sum_range_succ'] at hT'
  simp only [pow_zero, mul_one] at hT'
  have htail : -(∑ k ∈ Finset.range n, |F (k + 1) c * ρ ^ (k + 1)|) ≤
      ∑ k ∈ Finset.range n, F (k + 1) c * ρ ^ (k + 1) * σ ^ (k + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    refine neg_le_of_abs_le ?_
    rw [abs_mul (F (k + 1) c * ρ ^ (k + 1)), abs_pow σ]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)
  have h0 := h.lo_coeff (k := 0) (by omega)
  simp only [pow_zero, mul_one] at h0
  have hsum : (∑ k ∈ Finset.range n, |F (k + 1) c * ρ ^ (k + 1)|) * 2 ^ 80 ≤
      ((sumInt (fun k => (aget a (k + 1)).absHi + aget err (k + 1)) n : ℤ) : ℝ) := by
    rw [sumInt_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    exact h.abs_coeff_le (by have := Finset.mem_range.mp hk; omega)
  unfold lbVal at hlb
  rw [Nat.add_sub_cancel] at hlb
  have hlb' : (0 : ℝ) < (((aget a 0).lo - aget err 0 -
      sumInt (fun k => (aget a (k + 1)).absHi + aget err (k + 1)) n - B : ℤ) : ℝ) := by
    exact_mod_cast hlb
  have key : (0 : ℝ) < F 0 x * 2 ^ 80 := by
    rw [hxσ]
    have h1 : F 0 c - (∑ k ∈ Finset.range n, |F (k + 1) c * ρ ^ (k + 1)|) - (B : ℝ) / 2 ^ 80 ≤
        F 0 (c + ρ * σ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 80 ≠ 0)] at h2
    push_cast at hlb' h0 hsum
    linarith
  exact pos_of_mul_pos_left key (by positivity)

theorem pos_of_lbSecond {F : ℕ → ℝ → ℝ} (hF : IsJet F) {c ρ : ℝ} (hρ : 0 < ρ) (hc : ρ < c)
    {a err B K} (hK : 3 ≤ K) (h : CellData F c ρ a err B K) (hlb : 0 < lbSecond a err B K)
    (h0 : F 0 c = 0) (h1 : F 1 c = 0) {x : ℝ} (hx : x ∈ Icc (c - ρ) (c + ρ)) (hne : x ≠ c) :
    0 < F 0 x := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 3 := ⟨K - 3, by omega⟩
  -- the jet of the second derivative
  set G : ℕ → ℝ → ℝ := fun k x => (k + 1) * ((k + 1 + 1) * F (k + 1 + 1) x) with hGd
  have hG : IsJet G := by
    have := hF.shift.shift
    intro k y hy
    have h := this k y hy
    simpa only [hGd, Nat.cast_add, Nat.cast_one] using h
  have hF2 : ∀ y ∈ Icc (c - ρ) (c + ρ), 0 < F 2 y := by
    intro y hy
    set σ := (y - c) / ρ with hσd
    have hxσ : y = c + ρ * σ := by rw [hσd, mul_div_cancel₀ _ hρ.ne']; ring
    have hσ : |σ| ≤ 1 := by
      rw [hσd, abs_div, abs_of_pos hρ, div_le_one hρ, abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    set B' : ℝ := ((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((B : ℝ) / 2 ^ 80) / ρ ^ 2 with hB'
    have hB : ∀ z ∈ Icc (c - ρ) (c + ρ), |G (n + 1) z| * ρ ^ (n + 1) ≤ B' := by
      intro z hz
      have h2 := h.rem z hz
      rw [← le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 80)] at h2
      rw [hB', le_div_iff₀ (by positivity), hGd]
      dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 + 1)]
      have e : n + 1 + 1 + 1 = n + 3 := by omega
      rw [e]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2
        (by positivity : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)))
      rw [show n + 3 = n + 1 + 2 by omega, pow_add]
      push_cast; ring
    have hT := taylor_bound hG hρ hc (n + 1) hB hσ
    have hB0 : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (pow_nonneg hρ.le _)).trans
      (hB c ⟨by linarith, by linarith⟩)
    have hT' := (abs_le.mp (hT.trans (mul_le_of_le_one_right hB0
      (pow_le_one₀ (abs_nonneg _) hσ)))).1
    rw [Finset.sum_range_succ'] at hT'
    simp only [pow_zero, mul_one] at hT'
    have htail : -(∑ k ∈ Finset.range n, |G (k + 1) c * ρ ^ (k + 1)|) ≤
        ∑ k ∈ Finset.range n, G (k + 1) c * ρ ^ (k + 1) * σ ^ (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      refine neg_le_of_abs_le ?_
      rw [abs_mul (G (k + 1) c * ρ ^ (k + 1)), abs_pow σ]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)
    have hsum : (∑ k ∈ Finset.range n, |G (k + 1) c * ρ ^ (k + 1)|) * ρ ^ 2 * 2 ^ 80 ≤
        ((sumInt (fun i => (((i + 3) * (i + 2) : ℕ) : ℤ) *
          ((aget a (i + 3)).absHi + aget err (i + 3))) n : ℤ) : ℝ) := by
      rw [sumInt_eq, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have h3 := h.abs_coeff_le (k := k + 3) (by omega)
      have e : |G (k + 1) c * ρ ^ (k + 1)| * ρ ^ 2 * 2 ^ 80 =
          (((k + 3) * (k + 2) : ℕ) : ℝ) * (|F (k + 3) c * ρ ^ (k + 3)| * 2 ^ 80) := by
        rw [hGd]; dsimp only
        have e1 : k + 1 + 1 + 1 = k + 3 := by omega
        rw [e1, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ.le (k + 1)),
          abs_of_nonneg (pow_nonneg hρ.le (k + 3)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 + 1),
          show k + 3 = k + 1 + 2 by omega, pow_add ρ (k + 1) 2]
        push_cast; ring
      rw [e, Int.cast_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    have h2 := h.lo_coeff (k := 2) (by omega)
    have hlb' : (0 : ℝ) < ((2 * ((aget a 2).lo - aget err 2) -
        sumInt (fun i => (((i + 3) * (i + 2) : ℕ) : ℤ) *
          ((aget a (i + 3)).absHi + aget err (i + 3))) n -
        (((n + 3) * (n + 3 - 1) : ℕ) : ℤ) * B : ℤ) : ℝ) := by
      have := hlb
      unfold lbSecond at this
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have e31 : n + 3 - 1 = n + 2 := by omega
    rw [e31] at hlb'
    have hG0 : G 0 c = 2 * F 2 c := by rw [hGd]; dsimp only; norm_num
    have hGy : G 0 y = 2 * F 2 y := by rw [hGd]; dsimp only; norm_num
    rw [← hxσ, hGy, hG0] at hT'
    have key : (0 : ℝ) < 2 * F 2 y * ρ ^ 2 * 2 ^ 80 := by
      have h4 : 2 * F 2 c - (∑ k ∈ Finset.range n, |G (k + 1) c * ρ ^ (k + 1)|) - B' ≤
          2 * F 2 y := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4
        (show (0 : ℝ) ≤ ρ ^ 2 * 2 ^ 80 by positivity)
      have e5 : B' * (ρ ^ 2 * 2 ^ 80) =
          ((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * (B : ℝ) := by
        rw [hB']
        have : ρ ^ 2 ≠ 0 := by positivity
        field_simp
      rw [sub_mul, sub_mul, e5] at h5
      rw [Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul (((n + 3) * (n + 2) : ℕ) : ℤ),
        Int.cast_natCast, Nat.cast_mul] at hlb'
      have e2 : (((2 : ℤ)) : ℝ) = 2 := by norm_num
      rw [e2] at hlb'
      nlinarith
    have : 0 < 2 * F 2 y := pos_of_mul_pos_left
      (pos_of_mul_pos_left key (by positivity)) (by positivity)
    linarith
  -- convexity
  have hpos : ∀ y ∈ Icc (c - ρ) (c + ρ), 0 < y := fun y hy => by linarith [hy.1]
  have hd0 : ∀ y ∈ Icc (c - ρ) (c + ρ), HasDerivAt (F 0) (F 1 y) y := fun y hy => by
    simpa using hF 0 y (hpos y hy)
  have hd1 : ∀ y ∈ Icc (c - ρ) (c + ρ), HasDerivAt (F 1) (2 * F 2 y) y := fun y hy => by
    have := hF 1 y (hpos y hy)
    exact this.congr_deriv (by push_cast; ring)
  have hmono : StrictMonoOn (F 1) (Icc (c - ρ) (c + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y hy => (hd1 y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    rw [(hd1 y hy').deriv]
    exact mul_pos two_pos (hF2 y hy')
  have hcI : c ∈ Icc (c - ρ) (c + ρ) := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc x c ⊆ Icc (c - ρ) (c + ρ) := Icc_subset_Icc hx.1 hcI.2
    have hanti : StrictAntiOn (F 0) (Icc x c) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy => (hd0 y (hsub hy)).continuousAt.continuousWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      have hy' := hsub (Ioo_subset_Icc_self hy)
      rw [(hd0 y hy').deriv]
      have := hmono hy' hcI hy.2
      rwa [h1] at this
    have := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    rwa [h0] at this
  · have hsub : Icc c x ⊆ Icc (c - ρ) (c + ρ) := Icc_subset_Icc hcI.1 hx.2
    have hmono0 : StrictMonoOn (F 0) (Icc c x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun y hy => (hd0 y (hsub hy)).continuousAt.continuousWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      have hy' := hsub (Ioo_subset_Icc_self hy)
      rw [(hd0 y hy').deriv]
      have := hmono hcI hy' hy.1
      rwa [h1] at this
    have := hmono0 (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    rwa [h0] at this

end LJCheck
