import LJ.Mix.TauPair
import LJ.Mix.Solver

/-!
# A measurable, uniformly bounded choice of the profiles

`exists_family` chooses for every `σ > 0` a sharp minorant `P σ` of `phi σ` such that the values
`(P σ).f s` and `(P σ).g y` are measurable in `σ` and such that `(P σ).f` (for `σ > κ`) and
`(P σ).f - phi σ` (for `σ ≤ κ`) are bounded by `C exp(-π h s)`, and likewise for the transforms.
-/

open MeasureTheory Set
open scoped Real

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node CardinalData hexNode)
open LJCheck (tgJ dirA dirB dualA dualN dualN' HJ Sol dirFree dualFree th dD dE exN MeasEx Interp)

/-- The transform of `phi`. -/
noncomputable def phih (τ y : ℝ) : ℝ := eg τ (-(Mt' τ / Mt τ ^ 2)) (-(1 / Mt τ)) y

/-! ### Measurability of the data -/

section meas

variable {α : Type*} [MeasurableSpace α] {g : α → ℝ}

lemma meas_Th (j : ℕ) (hg : Measurable g) (h0 : ∀ a, 0 < g a) : Measurable fun a => Th j (g a) := by
  have hc : ContinuousOn (Th j) (Ioi 0) := fun u hu =>
    (hasDerivAt_Th j hu).continuousAt.continuousWithinAt
  exact (continuousOn_iff_continuous_restrict.mp hc).measurable.comp
    (hg.subtype_mk (h := fun a => h0 a))

lemma meas_th1 {j : ℕ} (hj : j ≤ 2) (hg : Measurable g) (h0 : ∀ a, 36269 / 10000 ≤ g a) :
    Measurable fun a => th j 1 (g a) := by
  have e : ∀ a, th j 1 (g a) = Real.exp (g a) / 6 * Th j (g a) := fun a => by
    rw [Th_eq_th hj (by linarith [h0 a])]
    have : Real.exp (g a) * Real.exp (-g a) = 1 := by rw [← Real.exp_add]; simp
    linear_combination -(th j 1 (g a)) * this
  simp only [e]
  exact ((Real.measurable_exp.comp hg).div_const 6).mul
    (meas_Th j hg fun a => by linarith [h0 a])

lemma meas_th0 {j : ℕ} (hj : j ≤ 2) (hg : Measurable g) (h0 : ∀ a, 36269 / 10000 ≤ g a) :
    Measurable fun a => th j 0 (g a) := by
  simp only [LJCheck.th_zero_eq]
  exact (Real.measurable_exp.comp hg.neg).mul (meas_th1 hj hg h0)

variable (hg : Measurable g) (h0 : ∀ a, 36269 / 10000 ≤ g a)

include hg h0

lemma meas_dirB : Measurable fun a => dirB (g a) :=
  (hg.mul (meas_th1 (by norm_num) hg h0)).neg

lemma meas_dirA : Measurable fun a => dirA (g a) :=
  ((meas_th1 (by norm_num) hg h0).neg.add (hg.mul (meas_th1 le_rfl hg h0))).add (meas_dirB hg h0)

lemma meas_dualN : Measurable fun a => dualN (g a) :=
  (((meas_th0 (by norm_num) hg h0).const_mul 6).const_add 1).sub
    (hg.mul ((meas_th0 (by norm_num) hg h0).const_mul 6))

lemma meas_dualA : Measurable fun a => dualA (g a) :=
  (meas_dualN hg h0).add ((hg.mul ((meas_th0 le_rfl hg h0).const_mul 6)).sub
    (((meas_th0 (by norm_num) hg h0).const_mul 6).const_mul 2))

lemma meas_dirFree (i : ℕ) : Measurable fun a => dirFree (g a) i := by
  unfold dirFree
  exact Measurable.ite (measurableSet_le hg measurable_const) measurable_const
    ((meas_th1 (by norm_num) hg h0).mul_const _)

lemma meas_dualFree (i : ℕ) : Measurable fun a => dualFree (g a) i := by
  have h1 : Measurable fun a => dE (g a) i := (hg.const_mul _).add_const _
  unfold dualFree
  exact Measurable.ite (measurableSet_le hg measurable_const) h1 ((meas_dualN hg h0).mul h1)

omit h0 in
lemma meas_tgJ {A B c : α → ℝ} (hA : Measurable A) (hB : Measurable B) (hc : Measurable c) {k : ℕ}
    (hk : k < 2) (s : ℝ) : Measurable fun a => c a * tgJ (g a) (A a) (B a) 0 k s := by
  have he : ∀ k, Measurable fun a => LJCheck.eJ (g a) k s := fun k => by
    unfold LJCheck.eJ
    exact (((hg.const_sub _).pow_const _).div_const _).mul
      (Real.measurable_exp.comp ((hg.mul_const _).const_sub _))
  refine hc.mul ?_
  unfold tgJ
  interval_cases k
  · simp only [if_pos, Nat.zero_le]
    exact (((he 0).mul (((hA.add (hB.const_mul _))).add_const _)).add_const _).add_const _
  · simp only [if_neg, one_ne_zero, le_refl, if_true, if_false]
    exact (((he 1).mul (((hA.add (hB.const_mul _))).add_const _)).add
      ((he _).mul (hB.add_const _))).add_const _

omit h0 in
lemma meas_Mt (h : ∀ a, 0 < g a) : Measurable fun a => Mt (g a) := hg.mul (meas_Th 1 hg h)

omit h0 in
lemma meas_Mt' (h : ∀ a, 0 < g a) : Measurable fun a => Mt' (g a) :=
  (meas_Th 1 hg h).sub (hg.mul (meas_Th 2 hg h))

omit hg h0 in
lemma meas_phi (hg : Measurable g) (h : ∀ a, 0 < g a) (s : ℝ) :
    Measurable fun a => phi (g a) s := by
  have mM := meas_Mt hg h
  have mM' := meas_Mt' hg h
  unfold phi ef
  exact (((mM'.div (mM.pow_const 2)).neg).add ((mM.const_div 1).neg.mul_const s)).mul
    (Real.measurable_exp.comp (hg.neg.mul_const s))

omit hg h0 in
lemma meas_phih (hg : Measurable g) (h : ∀ a, 0 < g a) (s : ℝ) :
    Measurable fun a => phih (g a) s := by
  have mM := meas_Mt hg h
  have mM' := meas_Mt' hg h
  have mb := (mM.const_div 1).neg
  have mk : Measurable fun a => kappa / g a := hg.const_div _
  have mk2 : Measurable fun a => kappa ^ 2 / g a := hg.const_div _
  unfold phih eg
  exact ((mk.mul (((mM'.div (mM.pow_const 2)).neg).add (mb.div hg))).add
    (((mk.mul (mb.div hg)).mul mk2).neg.mul_const s)).mul
    (Real.measurable_exp.comp (mk2.neg.mul_const s))

end meas

/-! ### Bounds of the data -/

lemma ah_bounds : 0 < π * h ∧ π * h ≤ 126 / 100 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  unfold OAI.SharpPlanar.h
  constructor
  · positivity
  · norm_num at h1 ⊢; linarith

lemma node_exp {r : ℝ} (hr1 : 1 ≤ r) :
    r * Real.exp (π * h * r - 36269 / 10000 * (r - 1)) ≤
      55 * Real.exp (-(1877 / 10000) * r) := by
  obtain ⟨a0, a1⟩ := ah_bounds
  have g1 : Real.exp (π * h * r - 36269 / 10000 * (r - 1)) ≤
      Real.exp (4 + -(1877 / 10000) * r - r) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have g2 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have g3 : Real.exp 4 ≤ 55 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h1.le 4
      _ ≤ 55 := by norm_num
  calc r * Real.exp (π * h * r - 36269 / 10000 * (r - 1))
      ≤ Real.exp r * Real.exp (4 + -(1877 / 10000) * r - r) :=
        mul_le_mul g2 g1 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp 4 * Real.exp (-(1877 / 10000) * r) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right g3 (Real.exp_pos _).le

lemma tgJ_one' (t A B r : ℝ) : tgJ t A B 0 1 r =
    Real.exp (π * h * r - t * (r - 1)) * ((π * h - t) * (A + (r - 1) * B) + B) := by
  unfold tgJ LJCheck.eJ
  simp
  ring

lemma node_raw {t A B : ℝ} (ht : 36269 / 10000 ≤ t) (hA : |A| ≤ 11 / 10)
    (hB : |B| ≤ 1003 / 1000 * t) {r : ℝ} (hr1 : 1 ≤ r) :
    |tgJ t A B 0 0 r| + |tgJ t A B 0 1 r| ≤
      100 / 55 * t ^ 2 * (r * Real.exp (π * h * r - t * (r - 1))) := by
  obtain ⟨a0, a1⟩ := ah_bounds
  set E := Real.exp (π * h * r - t * (r - 1)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hP : |A + (r - 1) * B| ≤ 1003 / 1000 * t * r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r - 1)]
    have := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ r - 1)
    nlinarith
  have e0 : tgJ t A B 0 0 r = E * (A + (r - 1) * B) := by rw [LJCheck.tgJ_zero]; ring
  have h1 : |tgJ t A B 0 0 r| ≤ E * (1003 / 1000 * t * r) := by
    rw [e0, abs_mul, abs_of_pos hE0]; exact mul_le_mul_of_nonneg_left hP hE0.le
  have h2 : |tgJ t A B 0 1 r| ≤ E * (t * (1003 / 1000 * t * r) + 1003 / 1000 * t) := by
    rw [tgJ_one', ← hE, abs_mul, abs_of_pos hE0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ hB)) hE0.le
    rw [abs_mul]
    refine mul_le_mul ?_ hP (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> linarith
  refine (add_le_add h1 h2).trans ?_
  have e : E * (1003 / 1000 * t * r) + E * (t * (1003 / 1000 * t * r) + 1003 / 1000 * t) =
      E * (1003 / 1000 * t * (r + t * r + 1)) := by ring
  rw [e, show 100 / 55 * t ^ 2 * (r * E) = E * (100 / 55 * t ^ 2 * r) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hE0.le
  have k1 : r + 1 ≤ 2 * r := by linarith
  have k2 : 2 * r ≤ 6 / 10 * (t * r) := by nlinarith
  have k3 : 0 ≤ t * r := by positivity
  calc 1003 / 1000 * t * (r + t * r + 1) ≤ 1003 / 1000 * t * (16 / 10 * (t * r)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 16048 / 10000 * (t ^ 2 * r) := by ring
    _ ≤ 100 / 55 * (t ^ 2 * r) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

lemma node_bound {t A B c : ℝ} (ht : 36269 / 10000 ≤ t) (hA : |A| ≤ 11 / 10)
    (hB : |B| ≤ 1003 / 1000 * t) (hc : 0 ≤ c) (n : Node) :
    |c * tgJ t A B 0 0 n.val| + |c * tgJ t A B 0 1 n.val| ≤
      c * t ^ 2 * 100 * Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast n.2.1
  have h1 := node_raw ht hA hB hr1
  have h2 : (n.val : ℝ) * Real.exp (π * h * n.val - t * (n.val - 1)) ≤
      55 * Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by
    refine le_trans ?_ (node_exp hr1)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg hc, ← mul_add]
  calc c * (|tgJ t A B 0 0 n.val| + |tgJ t A B 0 1 n.val|)
      ≤ c * (100 / 55 * t ^ 2 * (55 * Real.exp (-(1877 / 10000) * (n.val : ℝ)))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hc
    _ = _ := by ring

/-- A bound for the free data. -/
noncomputable def freeB : ℝ := ∑ i ∈ Finset.range 6,
  (|dD i| + |(LJCheck.dualD0 i : ℝ) / 1000000| + |(LJCheck.dualD1 i : ℝ) / 1000000|)

lemma free_term {i : ℕ} (hi : i < 6) :
    |dD i| + |(LJCheck.dualD0 i : ℝ) / 1000000| + |(LJCheck.dualD1 i : ℝ) / 1000000| ≤ freeB :=
  Finset.single_le_sum (f := fun i => |dD i| + |(LJCheck.dualD0 i : ℝ) / 1000000| +
    |(LJCheck.dualD1 i : ℝ) / 1000000|) (fun _ _ => by positivity) (Finset.mem_range.mpr hi)

lemma freeB_nonneg : 0 ≤ freeB := Finset.sum_nonneg fun _ _ => by positivity

lemma dirFree_le {t : ℝ} (ht : 36269 / 10000 ≤ t) {i : ℕ} (hi : i < 6) :
    |dirFree t i| ≤ t ^ 2 * freeB := by
  have h1 := free_term hi
  have h2 := abs_nonneg ((LJCheck.dualD0 i : ℝ) / 1000000)
  have h3 := abs_nonneg ((LJCheck.dualD1 i : ℝ) / 1000000)
  have h4 : |dD i| ≤ freeB := by linarith
  have ht2 : 2 ≤ t ^ 2 := by nlinarith
  obtain ⟨a0, -, a2⟩ := LJCheck.rj_small ht (j := 1) (by norm_num)
  unfold LJCheck.rj at a0 a2
  have h5 := abs_nonneg (dD i)
  unfold dirFree
  split
  · nlinarith
  · rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) h4 h5 (by positivity)

lemma dualFree_le {t : ℝ} (ht : 36269 / 10000 ≤ t) {i : ℕ} (hi : i < 6) :
    |dualFree t i| ≤ t ^ 2 * freeB := by
  have h1 := free_term hi
  have h2 := abs_nonneg ((LJCheck.dualD0 i : ℝ) / 1000000)
  have h3 := abs_nonneg ((LJCheck.dualD1 i : ℝ) / 1000000)
  have h4 := abs_nonneg (dD i)
  have h5 : |dE t i| ≤ t ^ 2 * freeB := by
    unfold dE
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
    have t1 : t ≤ t ^ 2 := by nlinarith
    have t2 : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  obtain ⟨n0, n1, -, -⟩ := LJCheck.dual_bounds ht
  unfold dualFree
  split
  · exact h5
  · rw [abs_mul, abs_of_pos n0]
    exact (mul_le_of_le_one_left (abs_nonneg _) n1).trans h5

lemma kappa_large : 36269 / 10000 ≤ kappa := le_trans (by norm_num) kappa_ge

lemma cDir_nonneg {τ : ℝ} (hτ : 0 < τ) : 0 ≤ cDir τ := by
  have := Mt_pos hτ
  unfold cDir; positivity

lemma cDir_le {τ : ℝ} (hτ : kappa ≤ τ) : cDir τ * τ ^ 2 ≤ 24 := by
  have ht := kappa_large.trans hτ
  have τ0 : 0 < τ := by linarith
  obtain ⟨a0, -, -⟩ := LJCheck.rj_small ht (j := 1) (by norm_num)
  unfold LJCheck.rj at a0
  have hM : 6 * τ * Real.exp (-τ) ≤ Mt τ := by
    unfold Mt
    rw [Th_eq_th (by norm_num) (by linarith)]
    have := Real.exp_pos (-τ)
    have h1 : 0 ≤ 6 * τ * Real.exp (-τ) := by positivity
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) hM 2
  have hM0 := Mt_pos τ0
  unfold cDir
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ τ ^ 2 * Real.exp (-τ) ^ 2 := by positivity
  nlinarith

lemma cDual_nonneg {τ : ℝ} (hτ : 0 < τ) : 0 ≤ cDual τ := by
  have := Mt_pos hτ
  have := kappa_pos
  unfold cDual; positivity

lemma dual_arg {τ : ℝ} (τ0 : 0 < τ) (hτ : τ ≤ kappa) : 36269 / 10000 ≤ kappa ^ 2 / τ := by
  have k0 := kappa_pos
  refine kappa_large.trans ?_
  rw [le_div_iff₀ τ0, pow_two]
  exact mul_le_mul_of_nonneg_left hτ k0.le

lemma Nt_ge {t : ℝ} (ht : 36269 / 10000 ≤ t) : 1 / 3 ≤ Nt t := by
  rw [(Nt_eq (by linarith)).1]
  have t0 : 0 < t := by linarith
  obtain ⟨z0, -, -⟩ := LJCheck.rj_small ht (j := 0) (by norm_num)
  have a := LJCheck.rj_one_small ht
  obtain ⟨a0, -, -⟩ := LJCheck.rj_small ht (j := 1) (by norm_num)
  have l1 := LJCheck.lin_exp_le (b := 0) ht (by norm_num)
  have l2 := LJCheck.exp_neg_36269
  unfold LJCheck.rj at z0 a a0
  unfold dualN
  rw [LJCheck.th_zero_eq, LJCheck.th_zero_eq]
  have hE := Real.exp_pos (-t)
  rw [sub_zero, sub_zero] at l1
  have h1 : t * Real.exp (-t) ≤ 97 / 1000 := by linarith
  have h2 : 0 ≤ Real.exp (-t) * th 0 1 t := mul_nonneg hE.le (by linarith)
  have h3 : t * Real.exp (-t) * th 1 1 t ≤ 97 / 1000 * (1003 / 1000) :=
    mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
  nlinarith

lemma cDual_le {τ : ℝ} (τ0 : 0 < τ) (hτ : τ ≤ kappa) :
    cDual τ * (kappa ^ 2 / τ) ^ 2 ≤ 24 := by
  have k0 := kappa_pos
  have ht := dual_arg τ0 hτ
  set t := kappa ^ 2 / τ with htd
  have t0 : 0 < t := by linarith
  have hN := Nt_ge ht
  have hM := Mt_dual τ0
  rw [← htd] at hM
  have hk9 : 9 ≤ kappa ^ 2 := by nlinarith [kappa_large]
  have h4 := Real.pow_div_factorial_le_exp t t0.le 4
  have h5 : t ^ 4 ≤ 24 * Real.exp t := by
    rw [div_le_iff₀ (by positivity)] at h4
    norm_num [Nat.factorial] at h4
    linarith
  have hE : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hE0 := Real.exp_pos (-t)
  have h6 : t ^ 4 * Real.exp (-t) ≤ 24 := by
    have := mul_le_mul_of_nonneg_right h5 hE0.le
    nlinarith
  have hτt : τ = kappa ^ 2 / t := by rw [htd]; field_simp
  have e : cDual τ * t ^ 2 = t ^ 4 * Real.exp (-t) / (kappa ^ 2 * Nt t ^ 2) := by
    have hN' : Nt t ≠ 0 := by linarith
    unfold cDual
    rw [← htd, hM, hτt]
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h7 : 1 / 9 ≤ Nt t ^ 2 := by nlinarith
  nlinarith

/-! ### The family -/

theorem exists_family : ∃ (P : ℝ → RadialPair) (C : ℝ), 0 < C ∧
    (∀ σ, 0 < σ → IsTauPair σ (P σ)) ∧
    (∀ σ, kappa < σ → ∀ s, 0 ≤ s → |(P σ).f s| ≤ C * Real.exp (-(π * h) * s) ∧
      |(P σ).g s| ≤ C * Real.exp (-(π * h) * s)) ∧
    (∀ σ, 0 < σ → σ ≤ kappa → ∀ s, 0 ≤ s →
      |(P σ).f s - phi σ s| ≤ C * Real.exp (-(π * h) * s) ∧
      |(P σ).g s - phih σ s| ≤ C * Real.exp (-(π * h) * s)) ∧
    (∀ s, 0 ≤ s → Measurable fun σ : Ioi (0 : ℝ) => (P σ.1).f s) ∧
    (∀ s, 0 ≤ s → Measurable fun σ : Ioi (0 : ℝ) => (P σ.1).g s) ∧
    (∀ σ, kappa < σ → ∃ p q, Sol (fun k s => cDir σ * tgJ σ (dirA σ) (dirB σ) 0 k s)
      (fun i => cDir σ * dirFree σ i) 0 1 p q ∧
      (∀ s, (P σ).f s = Real.exp (-(π * h) * s) * HJ p q 0 s) ∧
      ∀ y, (P σ).g y = Real.exp (-(π * h) * y) * HJ q p 0 y) := by
  classical
  have k0 := kappa_pos
  obtain ⟨_, _, _, env⟩ := LJCert.tauEnv
  have hbij := LJCheck.sys_bijective_of_blockOk env.hA
  obtain ⟨C, hC, hbd⟩ := LJCheck.interp_bound hbij
  haveI : Nonempty CardinalData := ⟨⟨0, 0, 0, 0⟩⟩
  haveI : Nonempty RadialPair := ⟨mkPair 0 ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩⟩
  have h1 : ∀ τ : ℝ, kappa ≤ τ → _ := fun τ hτ => tauPair_dir_full hτ
  choose! p1 q1 P1 S1 f1 g1 T1 _ using h1
  have h2 : ∀ τ : ℝ, 0 < τ → τ ≤ kappa → _ := fun τ h h' => tauPair_dual_full h h'
  choose! o2 p2 q2 P2 S2 f2 g2 T2 using h2
  have fB := freeB_nonneg
  set W := 24 * (100 + 3 * freeB) with hW
  -- bounds
  have ex : ∀ {c t : ℝ} {d : ℕ → ℝ} {i j k : ℕ}, 0 ≤ c → c * t ^ 2 ≤ 24 → i < 6 → j < 6 → k < 6 →
      (∀ i < 6, |d i| ≤ t ^ 2 * freeB) → |c * d i| + |c * d j| + |c * d k| ≤ W := by
    intro c t d i j k hc hct hi hj hk hd
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
    have a1 := mul_le_mul_of_nonneg_left (hd i hi) hc
    have a2 := mul_le_mul_of_nonneg_left (hd j hj) hc
    have a3 := mul_le_mul_of_nonneg_left (hd k hk) hc
    have a4 := mul_le_mul_of_nonneg_right hct fB
    rw [hW]
    linarith
  have nd : ∀ {c t : ℝ}, 0 ≤ c → c * t ^ 2 ≤ 24 → ∀ n : Node, c * t ^ 2 * 100 *
      Real.exp (-(1877 / 10000) * (n.val : ℝ)) ≤ W * Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by
    intro c t hc hct n
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [hW]; linarith
  have b1 : ∀ τ, kappa ≤ τ → ∀ s, 0 ≤ s → |HJ (p1 τ) (q1 τ) 0 s| ≤ C * W ∧
      |HJ (q1 τ) (p1 τ) 0 s| ≤ C * W := by
    intro τ hτ s hs
    have ht := kappa_large.trans hτ
    have c0 := cDir_nonneg (by linarith : 0 < τ)
    have c1 := cDir_le hτ
    obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := (S1 τ hτ).extra
    obtain ⟨d1, d2⟩ := LJCheck.dir_bounds ht
    refine hbd _ _ _ _ W (S1 τ hτ).interp ?_ ?_ (fun n =>
      (node_bound ht d1 d2 c0 n).trans (nd c0 c1 n)) s hs
    · unfold exN; rw [e1, e2, e3]
      exact ex c0 c1 (by norm_num) (by norm_num) (by norm_num) fun i hi => dirFree_le ht hi
    · unfold exN; rw [e4, e5, e6]
      exact ex c0 c1 (by norm_num) (by norm_num) (by norm_num) fun i hi => dirFree_le ht hi
  have b2 : ∀ τ, 0 < τ → τ ≤ kappa → ∀ s, 0 ≤ s → |HJ (p2 τ) (q2 τ) 0 s| ≤ C * W ∧
      |HJ (q2 τ) (p2 τ) 0 s| ≤ C * W := by
    intro τ τ0 hτ s hs
    have ht := dual_arg τ0 hτ
    have c0 := cDual_nonneg τ0
    have c1 := cDual_le τ0 hτ
    obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := (S2 τ τ0 hτ).extra
    obtain ⟨n0, n1, n2, n3⟩ := LJCheck.dual_bounds ht
    have hsum := LJCheck.dual_sum_le ht
    refine hbd _ _ _ _ W (S2 τ τ0 hτ).interp ?_ ?_ (fun n =>
      (node_bound ht ?_ ?_ c0 n).trans (nd c0 c1 n)) s hs
    · unfold exN; rw [e1, e2, e3]
      exact ex c0 c1 (by norm_num) (by norm_num) (by norm_num) fun i hi => dualFree_le ht hi
    · unfold exN; rw [e4, e5, e6]
      exact ex c0 c1 (by norm_num) (by norm_num) (by norm_num) fun i hi => dualFree_le ht hi
    · unfold dualA; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_pos n0]; nlinarith
  -- measurability
  have g1m : Measurable fun σ : Ioi (0 : ℝ) => max kappa σ.1 := measurable_const.max measurable_subtype_coe
  have m1 : ∀ s, 0 ≤ s → (Measurable fun σ : Ioi (0 : ℝ) =>
      HJ (p1 (max kappa σ.1)) (q1 (max kappa σ.1)) 0 s) ∧
      Measurable fun σ : Ioi (0 : ℝ) => HJ (q1 (max kappa σ.1)) (p1 (max kappa σ.1)) 0 s := by
    intro s hs
    have hk : ∀ σ : Ioi (0 : ℝ), kappa ≤ max kappa σ.1 := fun σ => le_max_left _ _
    have h0 : ∀ σ : Ioi (0 : ℝ), 36269 / 10000 ≤ max kappa σ.1 := fun σ => kappa_large.trans (hk σ)
    have hc : Measurable fun σ : Ioi (0 : ℝ) => cDir (max kappa σ.1) := by
      unfold cDir
      exact (((Real.measurable_exp.comp g1m.neg).const_mul 6).mul (Real.measurable_exp.comp g1m.neg)).div
        ((meas_Mt g1m fun σ => k0.trans_le (hk σ)).pow_const 2)
    refine LJCheck.interp_measurable hbij (u0 := fun σ : Ioi (0 : ℝ) => fun s =>
        cDir (max kappa σ.1) * tgJ (max kappa σ.1) (dirA (max kappa σ.1)) (dirB (max kappa σ.1)) 0 0 s)
      (u1 := fun σ : Ioi (0 : ℝ) => fun s =>
        cDir (max kappa σ.1) * tgJ (max kappa σ.1) (dirA (max kappa σ.1)) (dirB (max kappa σ.1)) 0 1 s)
      ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
      (fun n => meas_tgJ g1m (meas_dirA g1m h0) (meas_dirB g1m h0) hc (by norm_num) _)
      (fun n => meas_tgJ g1m (meas_dirA g1m h0) (meas_dirB g1m h0) hc (by norm_num) _)
      (fun σ => (S1 _ (hk σ)).interp) hs
    · simp only [fun σ : Ioi (0 : ℝ) => (S1 _ (hk σ)).extra.1.2.2]
      exact hc.mul (meas_dirFree g1m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S1 _ (hk σ)).extra.1.1]
      exact hc.mul (meas_dirFree g1m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S1 _ (hk σ)).extra.1.2.1]
      exact hc.mul (meas_dirFree g1m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S1 _ (hk σ)).extra.2.2.2]
      exact hc.mul (meas_dirFree g1m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S1 _ (hk σ)).extra.2.1]
      exact hc.mul (meas_dirFree g1m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S1 _ (hk σ)).extra.2.2.1]
      exact hc.mul (meas_dirFree g1m h0 _)
  have g2m : Measurable fun σ : Ioi (0 : ℝ) => min kappa σ.1 := measurable_const.min measurable_subtype_coe
  have p2m : ∀ σ : Ioi (0 : ℝ), 0 < min kappa σ.1 := fun σ => lt_min k0 σ.2
  have m2 : ∀ s, 0 ≤ s → (Measurable fun σ : Ioi (0 : ℝ) =>
      HJ (p2 (min kappa σ.1)) (q2 (min kappa σ.1)) 0 s) ∧
      Measurable fun σ : Ioi (0 : ℝ) => HJ (q2 (min kappa σ.1)) (p2 (min kappa σ.1)) 0 s := by
    intro s hs
    have hk : ∀ σ : Ioi (0 : ℝ), min kappa σ.1 ≤ kappa := fun σ => min_le_left _ _
    have g3m : Measurable fun σ : Ioi (0 : ℝ) => kappa ^ 2 / min kappa σ.1 := g2m.const_div _
    have h0 : ∀ σ : Ioi (0 : ℝ), 36269 / 10000 ≤ kappa ^ 2 / min kappa σ.1 :=
      fun σ => dual_arg (p2m σ) (hk σ)
    have hc : Measurable fun σ : Ioi (0 : ℝ) => cDual (min kappa σ.1) := by
      unfold cDual
      exact ((g3m.const_mul _).mul (Real.measurable_exp.comp g3m.neg)).div
        ((g2m.pow_const 3).mul ((meas_Mt g2m p2m).pow_const 2))
    refine LJCheck.interp_measurable hbij (u0 := fun σ : Ioi (0 : ℝ) => fun s =>
        cDual (min kappa σ.1) * tgJ (kappa ^ 2 / min kappa σ.1) (dualA (kappa ^ 2 / min kappa σ.1))
          (dualN (kappa ^ 2 / min kappa σ.1)) 0 0 s)
      (u1 := fun σ : Ioi (0 : ℝ) => fun s =>
        cDual (min kappa σ.1) * tgJ (kappa ^ 2 / min kappa σ.1) (dualA (kappa ^ 2 / min kappa σ.1))
          (dualN (kappa ^ 2 / min kappa σ.1)) 0 1 s)
      ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
      (fun n => meas_tgJ g3m (meas_dualA g3m h0) (meas_dualN g3m h0) hc (by norm_num) _)
      (fun n => meas_tgJ g3m (meas_dualA g3m h0) (meas_dualN g3m h0) hc (by norm_num) _)
      (fun σ => (S2 _ (p2m σ) (hk σ)).interp) hs
    · simp only [fun σ : Ioi (0 : ℝ) => (S2 _ (p2m σ) (hk σ)).extra.1.2.2]
      exact hc.mul (meas_dualFree g3m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S2 _ (p2m σ) (hk σ)).extra.1.1]
      exact hc.mul (meas_dualFree g3m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S2 _ (p2m σ) (hk σ)).extra.1.2.1]
      exact hc.mul (meas_dualFree g3m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S2 _ (p2m σ) (hk σ)).extra.2.2.2]
      exact hc.mul (meas_dualFree g3m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S2 _ (p2m σ) (hk σ)).extra.2.1]
      exact hc.mul (meas_dualFree g3m h0 _)
    · simp only [fun σ : Ioi (0 : ℝ) => (S2 _ (p2m σ) (hk σ)).extra.2.2.1]
      exact hc.mul (meas_dualFree g3m h0 _)
  have hphi : ∀ s, Measurable fun σ : Ioi (0 : ℝ) => phi (min kappa σ.1) s := meas_phi g2m p2m
  have hphih : ∀ s, Measurable fun σ : Ioi (0 : ℝ) => phih (min kappa σ.1) s := meas_phih g2m p2m
  -- the choice
  have hW0 : 0 < W := by rw [hW]; positivity
  have hcase : MeasurableSet {σ : Ioi (0 : ℝ) | σ.1 ≤ kappa} :=
    measurableSet_le measurable_subtype_coe measurable_const
  refine ⟨fun σ => if σ ≤ kappa then P2 σ else P1 σ, C * W, by positivity, fun σ hσ => ?_,
    fun σ hσ s hs => ?_, fun σ hσ hσ' s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun σ hσ => ?_⟩
  · dsimp only
    split
    · rename_i hk; exact T2 σ hσ hk
    · rename_i hk; exact T1 σ (not_le.mp hk).le
  · dsimp only
    rw [if_neg (not_le.mpr hσ), f1 σ hσ.le, g1 σ hσ.le, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    obtain ⟨a, a'⟩ := b1 σ hσ.le s hs
    exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_right a (Real.exp_pos _).le,
      by rw [mul_comm]; exact mul_le_mul_of_nonneg_right a' (Real.exp_pos _).le⟩
  · dsimp only
    rw [if_pos hσ', f2 σ hσ hσ', g2 σ hσ hσ']
    unfold phih
    rw [sub_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_neg, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    obtain ⟨a, a'⟩ := b2 σ hσ hσ' s hs
    exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_right a' (Real.exp_pos _).le,
      by rw [mul_comm]; exact mul_le_mul_of_nonneg_right a (Real.exp_pos _).le⟩
  · have e : (fun σ : Ioi (0 : ℝ) => (if σ.1 ≤ kappa then P2 σ.1 else P1 σ.1).f s) =
        fun σ : Ioi (0 : ℝ) => if σ.1 ≤ kappa then phi (min kappa σ.1) s -
          Real.exp (-(π * h) * s) * HJ (q2 (min kappa σ.1)) (p2 (min kappa σ.1)) 0 s
        else Real.exp (-(π * h) * s) * HJ (p1 (max kappa σ.1)) (q1 (max kappa σ.1)) 0 s := by
      funext σ
      by_cases hk : σ.1 ≤ kappa
      · rw [if_pos hk, if_pos hk, min_eq_right hk, f2 _ σ.2 hk]
      · have hk' := (not_le.mp hk).le
        rw [if_neg hk, if_neg hk, max_eq_right hk', f1 _ hk']
    rw [e]
    exact Measurable.ite hcase ((hphi s).sub ((m2 s hs).2.const_mul _)) ((m1 s hs).1.const_mul _)
  · have e : (fun σ : Ioi (0 : ℝ) => (if σ.1 ≤ kappa then P2 σ.1 else P1 σ.1).g s) =
        fun σ : Ioi (0 : ℝ) => if σ.1 ≤ kappa then phih (min kappa σ.1) s -
          Real.exp (-(π * h) * s) * HJ (p2 (min kappa σ.1)) (q2 (min kappa σ.1)) 0 s
        else Real.exp (-(π * h) * s) * HJ (q1 (max kappa σ.1)) (p1 (max kappa σ.1)) 0 s := by
      funext σ
      by_cases hk : σ.1 ≤ kappa
      · rw [if_pos hk, if_pos hk, min_eq_right hk, g2 _ σ.2 hk]
        rfl
      · have hk' := (not_le.mp hk).le
        rw [if_neg hk, if_neg hk, max_eq_right hk', g1 _ hk']
    rw [e]
    exact Measurable.ite hcase ((hphih s).sub ((m2 s hs).1.const_mul _)) ((m1 s hs).2.const_mul _)
  · dsimp only
    rw [if_neg (not_le.mpr hσ)]
    exact ⟨p1 σ, q1 σ, S1 σ hσ.le, f1 σ hσ.le, g1 σ hσ.le⟩

end LJ
