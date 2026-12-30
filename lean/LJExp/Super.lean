import LJLocal.GibbsConf
import LJLocal.GenPoint
import Mathlib.Algebra.Order.Chebyshev

/-!
# Superstability

`N` points in a square of side `1` have energy at least `c N^{1 + m/2} - C N` (Section 11.5, the
estimate before `eq:super`).  The square is divided into `g²` squares, `g = ⌊√(N/2)⌋`; by the
Cauchy-Schwarz inequality at least `N/2` pairs lie in a common small square.
-/

open Finset

namespace LJ.Exp

open LJ LJ.Local

variable {m n : ℝ}

/-- `V(r) ≥ c r^{-m} - C`. -/
lemma V_ge_pow (hn : 2 < n) (hm : n < m) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ r : ℝ, 0 < r → c * r ^ (-m) - C ≤ Gen.V m n r := by
  have hmn : 0 < m - n := by linarith
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  -- `m r^{-n} ≤ (n/2) r^{-m} + K`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → m * r ^ (-n) ≤ n / 2 * r ^ (-m) + K := by
    set r₀ : ℝ := (n / (2 * m)) ^ (1 / (m - n)) with hr₀
    have hq : 0 < n / (2 * m) := by positivity
    have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos hq _
    have hpow : r₀ ^ (m - n) = n / (2 * m) := by
      rw [hr₀, ← Real.rpow_mul hq.le, one_div, inv_mul_cancel₀ hmn.ne', Real.rpow_one]
    refine ⟨m * r₀ ^ (-n), by positivity, fun r hr => ?_⟩
    rcases le_total r r₀ with h | h
    · have h1 : r ^ (m - n) ≤ n / (2 * m) := hpow ▸ Real.rpow_le_rpow hr.le h hmn.le
      have h2 : r ^ (-n) = r ^ (m - n) * r ^ (-m) := by
        rw [← Real.rpow_add hr]; congr 1; ring
      have h3 : 0 < r ^ (-m) := Real.rpow_pos_of_pos hr _
      have h4 : m * r ^ (-n) ≤ n / 2 * r ^ (-m) := by
        rw [h2, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ h3.le
        calc m * r ^ (m - n) ≤ m * (n / (2 * m)) := mul_le_mul_of_nonneg_left h1 hm0.le
          _ = n / 2 := by field_simp
      have : 0 ≤ m * r₀ ^ (-n) := by positivity
      linarith
    · have h1 : r ^ (-n) ≤ r₀ ^ (-n) := Real.rpow_le_rpow_of_nonpos hr₀0 h (by linarith)
      have h3 : 0 ≤ n / 2 * r ^ (-m) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hm0.le
      linarith
  refine ⟨n / 2 / (m - n), K / (m - n), by positivity, by positivity, fun r hr => ?_⟩
  have h := hK r hr
  unfold Gen.V
  rw [div_mul_eq_mul_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hmn.le

/-- Number of the small square which contains the point. -/
noncomputable def subcell (g : ℕ) (z x : Plane) : ℤ × ℤ :=
  (⌊(g : ℝ) * (x 0 - z 0)⌋, ⌊(g : ℝ) * (x 1 - z 1)⌋)

lemma subcell_mem {g : ℕ} (hg : 1 ≤ g) {z x : Plane} (hx : x ∈ Local.square z 1) :
    subcell g z x ∈ Ico (0 : ℤ) g ×ˢ Ico (0 : ℤ) g := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have key : ∀ i : Fin 2, ⌊(g : ℝ) * (x i - z i)⌋ ∈ Ico (0 : ℤ) g := by
    intro i
    have h := hx i
    rw [mem_Ico]
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg hg0.le (by linarith [h.1]))
    · rw [Int.floor_lt]
      push_cast
      nlinarith [h.2]
  exact mem_product.mpr ⟨key 0, key 1⟩

lemma dist_of_subcell {g : ℕ} (hg : 1 ≤ g) {z x y : Plane} (h : subcell g z x = subcell g z y) :
    dist x y ≤ 2 / g := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have h0 : ∀ i : Fin 2, ⌊(g : ℝ) * (x i - z i)⌋ = ⌊(g : ℝ) * (y i - z i)⌋ := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have h1 : ∀ i : Fin 2, |(x - y) i| ≤ 1 / g := by
    intro i
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (h0 i)
    have e : (g : ℝ) * (x i - z i) - g * (y i - z i) = g * ((x - y) i) := by
      change _ = (g : ℝ) * (x i - y i); ring
    rw [e, abs_mul, abs_of_pos hg0] at h2
    rw [le_div_iff₀ hg0, mul_comm]
    exact h2.le
  rw [dist_eq_norm]
  calc ‖x - y‖ ≤ 2 * (1 / g) := norm_le_of_coord h1
    _ = 2 / g := by ring

/-- The number of ordered pairs in common small squares. -/
lemma pairs_ge {N g : ℕ} (hg : 1 ≤ g) {z : Plane} {x : Fin N → Plane} (hx : ∀ i, x i ∈ Local.square z 1) :
    (N : ℝ) ^ 2 / (g : ℝ) ^ 2 ≤
      ∑ i, ∑ j, if subcell g z (x i) = subcell g z (x j) then (1 : ℝ) else 0 := by
  classical
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  set T := Ico (0 : ℤ) g ×ˢ Ico (0 : ℤ) g with hT
  set k : ℤ × ℤ → ℝ := fun c => ∑ i, if subcell g z (x i) = c then (1 : ℝ) else 0 with hk
  have hcard : (T.card : ℝ) = (g : ℝ) ^ 2 := by
    rw [hT, card_product, Int.card_Ico]
    simp [pow_two]
  have h1 : ∑ c ∈ T, k c = N := by
    rw [hk, sum_comm]
    have : ∀ i : Fin N, ∑ c ∈ T, (if subcell g z (x i) = c then (1 : ℝ) else 0) = 1 := by
      intro i
      rw [sum_ite_eq, if_pos (subcell_mem hg (hx i))]
    simp [this]
  have h2 : ∑ c ∈ T, k c ^ 2 =
      ∑ i, ∑ j, if subcell g z (x i) = subcell g z (x j) then (1 : ℝ) else 0 := by
    have e : ∀ c, k c ^ 2 = ∑ i, ∑ j, (if subcell g z (x i) = c then (1 : ℝ) else 0) *
        (if subcell g z (x j) = c then (1 : ℝ) else 0) := by
      intro c; rw [pow_two, hk, sum_mul_sum]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have : ∀ c ∈ T, ((if subcell g z (x i) = c then (1 : ℝ) else 0) *
        (if subcell g z (x j) = c then (1 : ℝ) else 0)) =
        if subcell g z (x i) = c then
          (if subcell g z (x i) = subcell g z (x j) then (1 : ℝ) else 0) else 0 := by
      intro c _
      by_cases h : subcell g z (x i) = c
      · subst h; simp [eq_comm]
      · simp [h]
    rw [sum_congr rfl this, sum_ite_eq, if_pos (subcell_mem hg (hx i))]
  rw [← h2, div_le_iff₀ (by positivity), ← h1, ← hcard, mul_comm]
  exact sq_sum_le_card_mul_sum_sq

/-- Superstability in one square. -/
theorem super_cell (hn : 2 < n) (hm : n < m) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (z : Plane) (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      (∀ i, x i ∈ Local.square z 1) →
      c * (N : ℝ) ^ (1 + m / 2) - C * (N : ℝ) ^ 2 ≤ Gen.energy m n x := by
  classical
  obtain ⟨c₀, C₀, hc₀, hC₀, hV⟩ := V_ge_pow hn hm
  have hm0 : 0 < m := by linarith
  have h32 : (0 : ℝ) < (1 / 32) ^ (m / 2) := by positivity
  have h32' : ((1 : ℝ) / 32) ^ (m / 2) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  refine ⟨c₀ / 2 * (1 / 32) ^ (m / 2), C₀ + c₀, by positivity, by positivity, fun z N x hxi hx => ?_⟩
  -- one point or none
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have he : Gen.energy m n x = 0 := by
      unfold Gen.energy
      refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
      have := mem_Ioi.mp hj
      omega
    rw [he]
    interval_cases N
    · simp [Real.zero_rpow (show (1 + m / 2 : ℝ) ≠ 0 by positivity)]
    · simp only [Nat.cast_one, Real.one_rpow, one_pow, mul_one]
      nlinarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  -- the number of small squares
  set r : ℝ := √(N / 2) with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith)
  have hr2 : r ^ 2 = N / 2 := Real.sq_sqrt (by positivity)
  set g : ℕ := ⌊r⌋₊ with hgdef
  have hg : 1 ≤ g := Nat.le_floor (by simpa using hr1)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hgr : (g : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hgl : r / 2 ≤ g := by
    have := Nat.lt_floor_add_one r
    rw [← hgdef] at this
    linarith
  have hg2 : (g : ℝ) ^ 2 ≤ N / 2 := hr2 ▸ pow_le_pow_left₀ hg0.le hgr 2
  have hg3 : (N : ℝ) / 32 ≤ ((g : ℝ) / 2) ^ 2 := by nlinarith
  -- the energy of a pair in a common small square
  have hpair : ((N : ℝ) / 32) ^ (m / 2) ≤ (2 / (g : ℝ)) ^ (-m) := by
    have e : (2 / (g : ℝ)) ^ (-m) = (((g : ℝ) / 2) ^ 2) ^ (m / 2) := by
      rw [← Real.rpow_natCast ((g : ℝ) / 2) 2, ← Real.rpow_mul (by positivity),
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hg3 (by linarith)
  set q : ℝ := ((N : ℝ) / 32) ^ (m / 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hterm : ∀ i j : Fin N, c₀ * q * ((if subcell g z (x i) = subcell g z (x j) then (1 : ℝ) else 0) -
      if i = j then 1 else 0) - C₀ ≤ if i = j then (0 : ℝ) else Gen.V m n (dist (x i) (x j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hC₀.le]
    have hd : 0 < dist (x i) (x j) := dist_pos.mpr fun e => hij (hxi e)
    have h1 := hV _ hd
    have h2 : 0 < dist (x i) (x j) ^ (-m) := Real.rpow_pos_of_pos hd _
    rw [if_neg hij, if_neg hij]
    by_cases hs : subcell g z (x i) = subcell g z (x j)
    · rw [if_pos hs, sub_zero, mul_one]
      have h3 : q ≤ dist (x i) (x j) ^ (-m) :=
        hpair.trans (Real.rpow_le_rpow_of_nonpos hd (dist_of_subcell hg hs) (by linarith))
      nlinarith
    · rw [if_neg hs, sub_zero, mul_zero]
      nlinarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hterm i j
  rw [Gen.sum_offdiag_eq_two_energy] at hsum
  have hl : ∑ i : Fin N, ∑ j : Fin N, (c₀ * q *
      ((if subcell g z (x i) = subcell g z (x j) then (1 : ℝ) else 0) -
        if i = j then 1 else 0) - C₀) =
      c₀ * q * ((∑ i, ∑ j, if subcell g z (x i) = subcell g z (x j) then (1 : ℝ) else 0) - N) -
        C₀ * (N : ℝ) ^ 2 := by
    simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hl] at hsum
  have hp := pairs_ge hg hx
  have hp2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 / (g : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h5 : c₀ * q * N ≤ c₀ * q *
      ((∑ i, ∑ j, if subcell g z (x i) = subcell g z (x j) then (1 : ℝ) else 0) - N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : (N : ℝ) ^ (1 + m / 2) = N * (N : ℝ) ^ (m / 2) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h7 : q = (1 / 32) ^ (m / 2) * (N : ℝ) ^ (m / 2) := by
    rw [hq, div_eq_mul_one_div, mul_comm, Real.mul_rpow (by norm_num) (by linarith)]
  rw [h6]
  have h8 : c₀ / 2 * (1 / 32) ^ (m / 2) * (N * (N : ℝ) ^ (m / 2)) = c₀ * q * N / 2 := by
    rw [h7]; ring
  rw [h8]
  nlinarith [sq_nonneg (N : ℝ)]

end LJ.Exp