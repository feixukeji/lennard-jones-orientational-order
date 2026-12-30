import LJ.Num.HBounds
import LJCheck.Tau

/-! Soundness of the Taylor models used for the one-parameter family of profiles. -/

namespace LJCheck

lemma toNat_ge (x : ℤ) : (x : ℝ) ≤ ((x.toNat : ℕ) : ℝ) := by
  have h := Int.self_le_toNat x
  exact_mod_cast h

/-- `e^t - ∑_{m<4} t^m/m! ≤ t⁴/24 e^t` for `t ≥ 0`. -/
lemma exp_tail4 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t - ∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ) ≤ t ^ 4 / 24 * Real.exp t := by
  have hs : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h1 := (hasSum_nat_add_iff' 4).mpr hs
  have h2 := hs.mul_left (t ^ 4 / 24)
  refine hasSum_le (fun n => ?_) h1 h2
  have hf : (24 : ℝ) * (n.factorial : ℝ) ≤ ((n + 4).factorial : ℝ) := by
    have h := Nat.le_of_dvd (Nat.factorial_pos (n + 4)) (Nat.factorial_mul_factorial_dvd_factorial_add n 4)
    have h4 : (4 : ℕ).factorial = 24 := rfl
    rw [h4, mul_comm] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [pow_add, mul_comm (t ^ n), div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

lemma exp_taylor4 (x : ℝ) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 / 24 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (x : ℂ) 4
  have e : Complex.exp x - ∑ m ∈ Finset.range 4, (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6) : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (exp_tail4 (abs_nonneg x))

namespace TM

/-- `v` is a value at `z` of a cubic polynomial with coefficients in the balls of `a`. -/
def Mem (a : TM) (z v : ℝ) : Prop :=
  ∃ c0 c1 c2 c3 : ℝ, a.c0.Mem c0 ∧ a.c1.Mem c1 ∧ a.c2.Mem c2 ∧ a.c3.Mem c3 ∧
    v = c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3

variable {z : ℝ}

lemma mem_const {a : RB} {x : ℝ} (ha : a.Mem x) : (const a).Mem z x :=
  ⟨x, 0, 0, 0, ha, RB.mem_zero, RB.mem_zero, RB.mem_zero, by ring⟩

lemma mem_aff {a b : RB} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) : (aff a b).Mem z (x + y * z) :=
  ⟨x, y, 0, 0, ha, hb, RB.mem_zero, RB.mem_zero, by ring⟩

lemma mem_add {a b : TM} {v w : ℝ} (ha : a.Mem z v) (hb : b.Mem z w) : (a + b).Mem z (v + w) := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, g0, g1, g2, g3, rfl⟩ := hb
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, RB.mem_add h0 g0, RB.mem_add h1 g1, RB.mem_add h2 g2,
    RB.mem_add h3 g3, by ring⟩

lemma mem_neg {a : TM} {v : ℝ} (ha : a.Mem z v) : (-a).Mem z (-v) := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  exact ⟨-a0, -a1, -a2, -a3, RB.mem_neg h0, RB.mem_neg h1, RB.mem_neg h2, RB.mem_neg h3, by ring⟩

lemma mem_smul {c : RB} {a : TM} {x v : ℝ} (hc : c.Mem x) (ha : a.Mem z v) :
    (smul c a).Mem z (x * v) := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  exact ⟨x * a0, x * a1, x * a2, x * a3, RB.mem_mul hc h0, RB.mem_mul hc h1, RB.mem_mul hc h2,
    RB.mem_mul hc h3, by ring⟩

lemma mem_mulInt (k : ℤ) {a : TM} {v : ℝ} (ha : a.Mem z v) : (mulInt k a).Mem z (k * v) := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  exact ⟨k * a0, k * a1, k * a2, k * a3, RB.mem_mulInt k h0, RB.mem_mulInt k h1,
    RB.mem_mulInt k h2, RB.mem_mulInt k h3, by ring⟩

lemma mem_divNat {a : TM} {v : ℝ} {k : ℕ} (hk : 0 < k) (ha : a.Mem z v) :
    (divNat a k).Mem z (v / k) := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  exact ⟨a0 / k, a1 / k, a2 / k, a3 / k, RB.mem_divNat hk h0, RB.mem_divNat hk h1,
    RB.mem_divNat hk h2, RB.mem_divNat hk h3, by ring⟩

lemma mem_widen {a : TM} {v w : ℝ} (e : ℕ) (ha : a.Mem z v) (h : |w - v| * 2 ^ 80 ≤ e) :
    (widen a e).Mem z w := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  refine ⟨a0 + (w - (a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3)), a1, a2, a3,
    RB.mem_widen e h0 ?_, h1, h2, h3, by ring⟩
  rwa [add_sub_cancel_left]

lemma abs_mul_pow_le {x : ℝ} (hz : |z| ≤ 1) (n : ℕ) : |x * z ^ n| ≤ |x| := by
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

lemma mem_mul {a b : TM} {v w : ℝ} (hz : |z| ≤ 1) (ha : a.Mem z v) (hb : b.Mem z w) :
    (a * b).Mem z (v * w) := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, g0, g1, g2, g3, rfl⟩ := hb
  refine ⟨a0 * b0 + (a1 * b3 * z ^ 4 + a2 * b2 * z ^ 4 + a3 * b1 * z ^ 4 + a2 * b3 * z ^ 5 +
      a3 * b2 * z ^ 5 + a3 * b3 * z ^ 6), a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0,
    a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0, RB.mem_widen _ (RB.mem_mul h0 g0) ?_,
    RB.mem_add (RB.mem_mul h0 g1) (RB.mem_mul h1 g0),
    RB.mem_add (RB.mem_add (RB.mem_mul h0 g2) (RB.mem_mul h1 g1)) (RB.mem_mul h2 g0),
    RB.mem_add (RB.mem_add (RB.mem_add (RB.mem_mul h0 g3) (RB.mem_mul h1 g2)) (RB.mem_mul h2 g1))
      (RB.mem_mul h3 g0), by ring⟩
  rw [add_sub_cancel_left]
  refine le_trans ?_ (toNat_ge _)
  push_cast
  have p : (0 : ℝ) ≤ 2 ^ 80 := by positivity
  have q1 := RB.abs_le_absHi (RB.mem_mul h1 g3)
  have q2 := RB.abs_le_absHi (RB.mem_mul h2 g2)
  have q3 := RB.abs_le_absHi (RB.mem_mul h3 g1)
  have q4 := RB.abs_le_absHi (RB.mem_mul h2 g3)
  have q5 := RB.abs_le_absHi (RB.mem_mul h3 g2)
  have q6 := RB.abs_le_absHi (RB.mem_mul h3 g3)
  have r1 := mul_le_mul_of_nonneg_right (abs_mul_pow_le (x := a1 * b3) hz 4) p
  have r2 := mul_le_mul_of_nonneg_right (abs_mul_pow_le (x := a2 * b2) hz 4) p
  have r3 := mul_le_mul_of_nonneg_right (abs_mul_pow_le (x := a3 * b1) hz 4) p
  have r4 := mul_le_mul_of_nonneg_right (abs_mul_pow_le (x := a2 * b3) hz 5) p
  have r5 := mul_le_mul_of_nonneg_right (abs_mul_pow_le (x := a3 * b2) hz 5) p
  have r6 := mul_le_mul_of_nonneg_right (abs_mul_pow_le (x := a3 * b3) hz 6) p
  have t1 := abs_add_le (a1 * b3 * z ^ 4 + a2 * b2 * z ^ 4 + a3 * b1 * z ^ 4 + a2 * b3 * z ^ 5 +
      a3 * b2 * z ^ 5) (a3 * b3 * z ^ 6)
  have t2 := abs_add_le (a1 * b3 * z ^ 4 + a2 * b2 * z ^ 4 + a3 * b1 * z ^ 4 + a2 * b3 * z ^ 5)
      (a3 * b2 * z ^ 5)
  have t3 := abs_add_le (a1 * b3 * z ^ 4 + a2 * b2 * z ^ 4 + a3 * b1 * z ^ 4) (a2 * b3 * z ^ 5)
  have t4 := abs_add_le (a1 * b3 * z ^ 4 + a2 * b2 * z ^ 4) (a3 * b1 * z ^ 4)
  have t5 := abs_add_le (a1 * b3 * z ^ 4) (a2 * b2 * z ^ 4)
  have key := mul_le_mul_of_nonneg_right (t1.trans (add_le_add (t2.trans (add_le_add (t3.trans
    (add_le_add (t4.trans (add_le_add t5 le_rfl)) le_rfl)) le_rfl)) le_rfl)) p
  refine key.trans ?_
  simp only [add_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (r1.trans q1) (r2.trans q2))
    (r3.trans q3)) (r4.trans q4)) (r5.trans q5)) (r6.trans q6)

lemma mem_expAff {p q : RB} {x y : ℝ} (hz : |z| ≤ 1) (hp : p.Mem x) (hq : q.Mem y) :
    (expAff p q).Mem z (Real.exp (x + y * z)) := by
  rw [Real.exp_add]
  unfold expAff
  dsimp only
  refine mem_smul (mem_rbexp hp) ?_
  have ha := mem_absB hq
  have h2 := RB.mem_divNat (k := 2) (by norm_num) (RB.mem_mul hq hq)
  have h3 := RB.mem_divNat (k := 3) (by norm_num) (RB.mem_mul h2 hq)
  have hr := RB.mem_mul (RB.mem_divNat (k := 24) (by norm_num)
    (RB.mem_mul (RB.mem_mul ha ha) (RB.mem_mul ha ha))) (mem_rbexp ha)
  have h1 : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
  refine ⟨1 + (Real.exp (y * z) - (1 + y * z + (y * z) ^ 2 / 2 + (y * z) ^ 3 / 6)), y,
    y * y / (2 : ℕ), y * y / (2 : ℕ) * y / (3 : ℕ), RB.mem_widen _ h1 ?_, hq, h2, h3, ?_⟩
  · rw [add_sub_cancel_left]
    refine le_trans ?_ (toNat_ge _)
    refine abs_le_hi hr ((exp_taylor4 (y * z)).trans ?_)
    have h0 : |y * z| ≤ |y| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h0 4
    have h5 := Real.exp_le_exp.mpr h0
    calc |y * z| ^ 4 / 24 * Real.exp |y * z| ≤ |y| ^ 4 / 24 * Real.exp |y| :=
          mul_le_mul (by linarith) h5 (Real.exp_pos _).le (by positivity)
      _ = |y| * |y| * (|y| * |y|) / ((24 : ℕ) : ℝ) * Real.exp |y| := by push_cast; ring
  · push_cast; ring

/-- The linear term dominates: the cubic is monotone on `[-1, 1]`. -/
lemma cubic_bound {c1 c2 c3 : ℝ} (hz : |z| ≤ 1) (h : 2 * |c2| + 3 * |c3| ≤ |c1|) :
    |c1 * z + c2 * z ^ 2 + c3 * z ^ 3 - c2| ≤ |c1 + c3| := by
  obtain ⟨z1, z2⟩ := abs_le.mp hz
  have main : ∀ {d1 d2 d3 : ℝ}, 2 * |d2| + 3 * |d3| ≤ d1 →
      |d1 * z + d2 * z ^ 2 + d3 * z ^ 3 - d2| ≤ d1 + d3 := by
    intro d1 d2 d3 hd
    have a2 := abs_nonneg d2
    have a3 := abs_nonneg d3
    have hsq : z ^ 2 ≤ 1 := by nlinarith
    have b1 : |d3 * (1 + z + z ^ 2)| ≤ 3 * |d3| := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ a3
      rw [abs_le]; constructor <;> nlinarith
    have b2 : |d2 * (1 + z)| ≤ 2 * |d2| := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ a2
      rw [abs_le]; constructor <;> linarith
    have b3 : |d3 * (1 - z + z ^ 2)| ≤ 3 * |d3| := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ a3
      rw [abs_le]; constructor <;> nlinarith
    have b4 : |d2 * (1 - z)| ≤ 2 * |d2| := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ a2
      rw [abs_le]; constructor <;> linarith
    have p1 : 0 ≤ (1 - z) * (d1 + d3 * (1 + z + z ^ 2) + d2 * (1 + z)) := by
      refine mul_nonneg (by linarith) ?_
      linarith [(abs_le.mp b1).1, (abs_le.mp b2).1]
    have p2 : 0 ≤ (1 + z) * (d1 + d3 * (1 - z + z ^ 2) - d2 * (1 - z)) := by
      refine mul_nonneg (by linarith) ?_
      linarith [(abs_le.mp b3).1, (abs_le.mp b4).2]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  rcases le_total 0 c1 with hc | hc
  · rw [abs_of_nonneg hc] at h
    exact (main h).trans (le_abs_self _)
  · rw [abs_of_nonpos hc] at h
    have h' := main (d1 := -c1) (d2 := -c2) (d3 := -c3) (by rw [abs_neg, abs_neg]; exact h)
    have e : -c1 * z + -c2 * z ^ 2 + -c3 * z ^ 3 - -c2 =
        -(c1 * z + c2 * z ^ 2 + c3 * z ^ 3 - c2) := by ring
    rw [e, abs_neg] at h'
    refine h'.trans ?_
    have := neg_abs_le (c1 + c3)
    linarith

lemma mem_coll {a : TM} {v : ℝ} (hz : |z| ≤ 1) (ha : a.Mem z v) : a.coll.Mem v := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, rfl⟩ := ha
  unfold coll
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  split
  · rename_i hc
    have hc' : (2 * a.c2.absHi + 3 * a.c3.absHi : ℝ) ≤ |(a.c1.mid : ℝ)| - a.c1.rad := by
      have h : ((2 * a.c2.absHi + 3 * a.c3.absHi : ℤ) : ℝ) ≤
          (((a.c1.mid.natAbs : ℤ) - a.c1.rad : ℤ) : ℝ) := by exact_mod_cast hc
      push_cast at h
      exact h
    have q2 := RB.abs_le_absHi h2
    have q3 := RB.abs_le_absHi h3
    have q1 : |(a.c1.mid : ℝ)| - a.c1.rad ≤ |a1| * 2 ^ 80 := by
      have h : |a1 * 2 ^ 80 - (a.c1.mid : ℝ)| ≤ (a.c1.rad : ℝ) := h1
      have t := abs_sub_abs_le_abs_sub (a.c1.mid : ℝ) (a1 * 2 ^ 80)
      rw [abs_sub_comm (a.c1.mid : ℝ), abs_mul, abs_of_pos p] at t
      linarith
    have key : 2 * |a2| + 3 * |a3| ≤ |a1| := by
      refine le_of_mul_le_mul_right ?_ p
      calc (2 * |a2| + 3 * |a3|) * 2 ^ 80 = 2 * (|a2| * 2 ^ 80) + 3 * (|a3| * 2 ^ 80) := by ring
        _ ≤ 2 * (a.c2.absHi : ℝ) + 3 * (a.c3.absHi : ℝ) := by linarith
        _ ≤ |a1| * 2 ^ 80 := hc'.trans q1
    refine RB.mem_widen _ (RB.mem_add h0 h2) ?_
    refine le_trans ?_ (toNat_ge _)
    have e : a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 - (a0 + a2) =
        a1 * z + a2 * z ^ 2 + a3 * z ^ 3 - a2 := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right (cubic_bound hz key) p.le).trans
      (RB.abs_le_absHi (RB.mem_add h1 h3))
  · have h22 := RB.mem_divNat (k := 2) (by norm_num) h2
    refine RB.mem_widen _ (RB.mem_add h0 h22) ?_
    refine le_trans ?_ (toNat_ge _)
    push_cast
    have q1 := RB.abs_le_absHi h1
    have q2 := RB.abs_le_absHi h22
    have q3 := RB.abs_le_absHi h3
    have hz2 : |2 * z ^ 2 - 1| ≤ 1 := by
      have h0 := sq_nonneg z
      have h1 : z ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz
      rw [abs_le]; constructor <;> linarith
    have e : a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 - (a0 + a2 / 2) =
        a1 * z ^ 1 + a2 / 2 * (2 * z ^ 2 - 1) + a3 * z ^ 3 := by ring
    push_cast at q2
    rw [e]
    have r1 := abs_mul_pow_le (x := a1) hz 1
    have r3 := abs_mul_pow_le (x := a3) hz 3
    have r2 : |a2 / 2 * (2 * z ^ 2 - 1)| ≤ |a2 / 2| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz2
    have t := (abs_add_le (a1 * z ^ 1 + a2 / 2 * (2 * z ^ 2 - 1)) (a3 * z ^ 3)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add r1 r2)) r3)
    refine (mul_le_mul_of_nonneg_right t p.le).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add q1 q2) q3

end TM

end LJCheck
