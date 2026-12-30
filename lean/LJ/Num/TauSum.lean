import LJ.Num.TauPos
import LJ.Num.Zeta

/-! Theta sums, the targets and the rows (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open LJ (NZ)
open OAI.SharpPlanar (h hexNat Node X)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-! ### Sums over the lattice as sums over a sector -/

/-- The quadratic form on the sector `m ≥ 1`, `n ≥ 0`. -/
def q6 (mn : ℕ × ℕ) : ℕ := (mn.1 + 1) ^ 2 + (mn.1 + 1) * mn.2 + mn.2 ^ 2

lemma q6_ge (mn : ℕ × ℕ) : mn.1 + mn.2 + 1 ≤ q6 mn := by
  obtain ⟨m, n⟩ := mn
  unfold q6
  dsimp only
  nlinarith [Nat.zero_le (m * n), Nat.zero_le (n ^ 2), Nat.zero_le (m ^ 2)]

lemma hexNat_sec (x : Fin 6 × ℕ × ℕ) : hexNat (secEquiv x).1 = q6 x.2 := by
  have e : (hexNat (secEquiv x).1 : ℝ) = qf (sec x) := LJ.hexNat_cast _
  have e2 : qf (sec x) = (q6 x.2 : ℝ) := by
    unfold sec
    rw [qf_rot]
    unfold qf q6
    push_cast
    ring
  exact_mod_cast e.trans e2

/-- Sums over the nonzero lattice vectors. -/
lemma tsum_sector {F : ℕ → ℝ} (hs : Summable fun mn : ℕ × ℕ => F (q6 mn)) :
    Summable (fun p : NZ => F (hexNat p.1)) ∧
      ∑' p : NZ, F (hexNat p.1) = 6 * ∑' mn : ℕ × ℕ, F (q6 mn) := by
  have hs' : Summable (fun x : Fin 6 × ℕ × ℕ => F (q6 x.2)) := by
    refine Summable.of_norm ?_
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun _ => hs.norm, Summable.of_finite⟩
  have hcomp : ∀ x : Fin 6 × ℕ × ℕ, F (hexNat (secEquiv x).1) = F (q6 x.2) := fun x => by
    rw [hexNat_sec]
  have h1 : Summable (fun p : NZ => F (hexNat p.1)) :=
    secEquiv.summable_iff.mp (hs'.congr fun x => (hcomp x).symm)
  refine ⟨h1, ?_⟩
  rw [← secEquiv.tsum_eq (fun p : NZ => F (hexNat p.1)), tsum_congr hcomp, hs'.tsum_prod,
    tsum_fintype]
  simp

/-! ### Exponential sums -/

/-- `∑ n^j c(n) e^{-(n-σ)t} / 6`, `c(n)` the number of lattice vectors with `|v|² = n`. -/
noncomputable def thF (j : ℕ) (σ t : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ j * Real.exp (-((n : ℝ) - σ) * t)

noncomputable def th (j : ℕ) (σ t : ℝ) : ℝ := ∑' mn : ℕ × ℕ, thF j σ t (q6 mn)

lemma thF_nonneg (j : ℕ) (σ t : ℝ) (n : ℕ) : 0 ≤ thF j σ t n := by unfold thF; positivity

lemma geom_half : (∑' n : ℕ, Real.exp (-(1 / 2)) ^ n) ≤ 2545 / 1000 ∧
    Summable (fun n : ℕ => Real.exp (-(1 / 2)) ^ n) := by
  have h1 : (1648 : ℝ) / 1000 ≤ Real.exp (1 / 2) := by
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le ?_
    rw [h2]
    exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h3 : Real.exp (-(1 / 2)) ≤ 1000 / 1648 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), inv_div]
    exact h1
  have h0 := (Real.exp_pos (-(1 / 2))).le
  have hlt : Real.exp (-(1 / 2)) < 1 := by linarith
  refine ⟨?_, summable_geometric_of_lt_one h0 hlt⟩
  rw [tsum_geometric_of_lt_one h0 hlt, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- The shells `≤ 12` in the sector. -/
def sec12 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0), (1, 2)}

lemma q6_far {mn : ℕ × ℕ} (h : mn ∉ sec12) : 13 ≤ q6 mn := by
  by_contra hc
  obtain ⟨m, n⟩ := mn
  have h1 := q6_ge (m, n)
  dsimp only at h1
  have hm : m < 3 := by
    by_contra hm
    have : 16 ≤ (m + 1) ^ 2 := by nlinarith
    unfold q6 at hc
    dsimp only at hc
    omega
  have hn : n < 4 := by
    by_contra hn
    have : 16 ≤ n ^ 2 := by nlinarith
    unfold q6 at hc
    dsimp only at hc
    omega
  interval_cases m <;> interval_cases n <;> revert h hc <;> decide

lemma sum_sec12 (F : ℕ → ℝ) : ∑ mn ∈ sec12, F (q6 mn) =
    F 1 + F 3 + F 4 + 2 * F 7 + F 9 + F 12 := by
  have e : ∑ mn ∈ sec12, F (q6 mn) = F 1 + (F 3 + (F 4 + (F 7 + (F 7 + (F 9 + F 12))))) := by
    unfold sec12
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    rfl
  rw [e]; ring

/-- The majorant of the far shells. -/
lemma thF_far {j : ℕ} (hj : j ≤ 2) {σ t : ℝ} (hσ : σ ≤ 1) (ht : 18 / 5 ≤ t) {mn : ℕ × ℕ}
    (h : 13 ≤ q6 mn) : thF j σ t (q6 mn) ≤ 64 * Real.exp (-34) *
      (Real.exp (-(1 / 2)) ^ mn.1 * Real.exp (-(1 / 2)) ^ mn.2) := by
  have hge : ((mn.1 : ℝ) + mn.2 + 1) ≤ q6 mn := by exact_mod_cast q6_ge mn
  set q : ℝ := (q6 mn : ℝ) with hq
  have hq13 : 13 ≤ q := by rw [hq]; exact_mod_cast h
  have h1 : q ^ j ≤ q ^ 2 := pow_le_pow_right₀ (by linarith) hj
  have h2 : q ^ 2 ≤ 64 * Real.exp ((q - 1) / 4) := by
    have h3 := Real.add_one_le_exp ((q - 1) / 8)
    have h4 : Real.exp ((q - 1) / 4) = Real.exp ((q - 1) / 8) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h5 := pow_le_pow_left₀ (by linarith : 0 ≤ (q - 1) / 8 + 1) h3 2
    rw [h4]
    nlinarith
  have h6 : Real.exp (-(q - σ) * t) ≤ Real.exp (-(q - 1) * (18 / 5)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  unfold thF
  refine (mul_le_mul (h1.trans h2) h6 (Real.exp_pos _).le (by positivity)).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  linarith

lemma majF_summable : Summable (fun mn : ℕ × ℕ =>
    64 * Real.exp (-34) * (Real.exp (-(1 / 2)) ^ mn.1 * Real.exp (-(1 / 2)) ^ mn.2)) ∧
    ∑' mn : ℕ × ℕ, 64 * Real.exp (-34) *
      (Real.exp (-(1 / 2)) ^ mn.1 * Real.exp (-(1 / 2)) ^ mn.2) ≤ 9 / 10 ^ 13 := by
  obtain ⟨hg, hs⟩ := geom_half
  have h0 : ∀ n : ℕ, 0 ≤ Real.exp (-(1 / 2)) ^ n := fun n => by positivity
  have hprod := hs.mul_of_nonneg hs h0 h0
  refine ⟨hprod.mul_left _, ?_⟩
  rw [tsum_mul_left, ← hs.tsum_mul_tsum hs hprod]
  have h1 : (∑' n : ℕ, Real.exp (-(1 / 2)) ^ n) * (∑' n : ℕ, Real.exp (-(1 / 2)) ^ n) ≤
      2545 / 1000 * (2545 / 1000) :=
    mul_le_mul hg hg (tsum_nonneg h0) (by norm_num)
  have h2 : Real.exp (-34) ≤ (2.718 ^ 34)⁻¹ := by
    have e : Real.exp 34 = Real.exp 1 ^ 34 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, e]
    refine inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) ?_ 34)
    exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1
    (mul_nonneg (tsum_nonneg h0) (tsum_nonneg h0)) (by positivity)).trans ?_
  norm_num

lemma th_summable {j : ℕ} (hj : j ≤ 2) {σ t : ℝ} (hσ : σ ≤ 1) (ht : 18 / 5 ≤ t) :
    Summable (fun mn : ℕ × ℕ => thF j σ t (q6 mn)) := by
  refine Summable.of_norm_bounded_eventually majF_summable.1 ?_
  rw [Filter.eventually_cofinite]
  refine sec12.finite_toSet.subset fun mn hmn => ?_
  by_contra hc
  refine hmn ?_
  rw [Real.norm_of_nonneg (thF_nonneg _ _ _ _)]
  exact thF_far hj hσ ht (q6_far hc)

/-- The enclosure of a theta sum by its first six shells. -/
lemma th_near {j : ℕ} (hj : j ≤ 2) {σ t : ℝ} (hσ : σ ≤ 1) (ht : 18 / 5 ≤ t) :
    |th j σ t - (thF j σ t 1 + thF j σ t 3 + thF j σ t 4 + 2 * thF j σ t 7 + thF j σ t 9 +
      thF j σ t 12)| ≤ 9 / 10 ^ 13 := by
  have hs := th_summable hj hσ ht
  rw [← sum_sec12, th, ← hs.sum_add_tsum_subtype_compl sec12, add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun _ => thF_nonneg _ _ _ _)]
  have h1 := Summable.tsum_le_tsum (fun mn : {mn // mn ∉ sec12} =>
    thF_far hj hσ ht (q6_far mn.2)) (hs.subtype _) (majF_summable.1.subtype _)
  have h2 := majF_summable.1.sum_add_tsum_subtype_compl sec12
  have h3 : 0 ≤ ∑ mn ∈ sec12, 64 * Real.exp (-34) *
      (Real.exp (-(1 / 2)) ^ mn.1 * Real.exp (-(1 / 2)) ^ mn.2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact h1.trans (by linarith [majF_summable.2])

end LJCheck
