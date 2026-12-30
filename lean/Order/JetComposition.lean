import Order.ProductJets
import Orient.Swap.Step

noncomputable section
open LJ Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet

def polynomialArg (X : Cloud) (R : ℝ) (d : ℕ) (g : Fun) :=
  ContinuousAt g id ∧ Bound X 8 g (R^d)

-- H i is the i-th outer derivative. Only the derivative identities
-- are used near id; the common size A is evaluated at g id.
private lemma chain_bound {X : Cloud} {R A : ℝ} {d : ℕ} {g : Fun}
    (hr : (2:ℝ)^8 ≤ R) (H : ℕ → ℝ → ℝ)
    (rule : ∀ i < 8, ∀ᶠ u in 𝓝 (id : Map), HasDerivAt (H i) (H (i+1) (g u)) (g u))
    (size : ∀ i ≤ 8, |H i (g id)| ≤ A)
    (k i : ℕ) (hi : i+k ≤ 8) (b : Bound X k g (R^d)) :
    Bound X k (H i ∘ g) (R^((d+1)*k)*A) := by
  have r : 1 ≤ R := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hr
  induction k generalizing i with
  | zero =>
    rw [Bound, Nat.mul_zero, pow_zero, one_mul]
    exact size i hi
  | succ k ih =>
    have tail := ih (i+1) (by omega) b.down
    rw [Bound] at b ⊢
    have chain (o) (ho : Allowed X o) :
        ∀ᶠ u in 𝓝 (id : Map), HasDerivAt (fun t => H i (g (line u o t)))
          (H (i+1) (g u) * diff o g u) 0 := by
      filter_upwards [rule i (by omega), b.2.1 o ho] with u outer inner
      exact outer.comp_of_eq 0 inner.hasDerivAt (by rw [at_zero])
    refine ⟨?_, fun o ho => (chain o ho).mono fun _ h => h.differentiableAt, ?_⟩
    · have v := size i (by omega)
      exact v.trans (le_mul_of_one_le_left ((abs_nonneg _).trans v) (one_le_pow₀ r))
    intro o ho
    refine ((tail.mul (b.2.2 o ho)).weaken ?_).congr
      ((chain o ho).mono fun _ h => h.deriv.symm)
    have le : (2:ℝ)^k ≤ R :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k ≤ 8)).trans hr
    refine (mul_le_mul_of_nonneg_right le (mul_nonneg tail.nonneg (b.2.2 o ho).nonneg)).trans_eq ?_
    rw [Nat.mul_succ, pow_add, pow_succ R d]
    ring

private lemma relative_chain {F : ℝ → ℝ} (smooth : ContDiff ℝ 8 F)
    (unit : ∀ x, F x ∈ Icc (0:ℝ) 1)
    {K : ℝ} {m : ℕ} (one : 1 ≤ K)
    (der : ∀ i : ℕ, i ≤ 8 → ∀ x,
      |iteratedDeriv i F x| ≤ K * (1+|log (F x)|)^m * F x)
    {R : ℝ} {X : Cloud} {g : Fun} {d : ℕ} (hr : (2:ℝ)^8 ≤ R) (large : K ≤ R)
    (b : Bound X 8 g (R^d)) :
    RelativeCut X R ((d+1)*8+1+m) (F ∘ g) := by
  have rule (i : ℕ) (hi : i < 8) : ∀ᶠ u in 𝓝 (id : Map),
      HasDerivAt (iteratedDeriv i F) (iteratedDeriv (i+1) F (g u)) (g u) := by
    rw [iteratedDeriv_succ]
    have dif := ((contDiff_nat_iff_iteratedDeriv (n := 8)).mp smooth).2 i hi
    exact .of_forall fun u => (dif (g u)).hasDerivAt
  have bound := chain_bound hr (fun i => iteratedDeriv i F) rule
    (fun i hi => der i hi (g id)) 8 0 le_rfl b
  rw [iteratedDeriv_zero] at bound
  refine ⟨unit _, bound.weaken ?_⟩
  let x := F (g id)
  let n := (d+1)*8
  let D := n+1+m
  have r := one.trans large
  have hx : x ∈ Icc (0:ℝ) 1 := unit _
  have price : R^n*K ≤ R^D :=
    (mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ R^n)).trans
      ((pow_succ R n).symm.le.trans (pow_le_pow_right₀ r (Nat.le_add_right _ m)))
  have arg : 1+|log x| ≤ 1+max 0 (R^D-log x) := by
    rw [abs_of_nonpos (Real.log_nonpos hx.1 hx.2)]
    linarith only [le_max_right (0:ℝ) (R^D-log x), show 0 ≤ R^D by positivity]
  change R^n*(K*(1+|log x|)^m*x) ≤ loss R D x * x
  rw [← mul_assoc, ← mul_assoc, loss]
  apply mul_le_mul_of_nonneg_right _ hx.1
  exact mul_le_mul price ((pow_le_pow_left₀ (by positivity) arg m).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (le_max_left _ _)) (Nat.le_add_left ..)))
    (by positivity) (by positivity)

theorem compose_jets {F : ℝ → ℝ} (smooth : ContDiff ℝ 8 F)
    (unit : ∀ x, F x ∈ Icc (0:ℝ) 1)
    {K : ℝ} {m : ℕ} (one : 1 ≤ K)
    (der : ∀ i : ℕ, i ≤ 8 → ∀ x,
      |iteratedDeriv i F x| ≤ K * (1+|log (F x)|)^m * F x) (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (g : Fun),
      polynomialArg X R d g → RelativeCut X R D (F ∘ g) := by
  refine ⟨(d+1)*8+1+m, ?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ)^8), eventually_ge_atTop K] with R hr large
  exact fun _ _ h => relative_chain smooth unit one der hr large h.2

private lemma step_bounds : ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧ ∀ i : ℕ, i ≤ 8 → ∀ x,
    |iteratedDeriv i step01 x| ≤ K * (1+|log (step01 x)|)^m * step01 x := by
  choose c a nn h using step_relative
  let I := Finset.range 9
  refine ⟨1 + ∑ i ∈ I, c i, ∑ i ∈ I, a i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nn i), ?_⟩
  intro i hi x
  have mem : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hc : c i ≤ 1 + ∑ j ∈ I, c j :=
    (Finset.single_le_sum (f := c) (fun j _ => nn j) mem).trans (le_add_of_nonneg_left zero_le_one)
  have ha : a i ≤ ∑ j ∈ I, a j := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) mem
  exact (h i x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) ha)
      (by positivity) ((nn i).trans hc)) (step_range x).1)

private lemma step_reflect (x : ℝ) : 1-step01 x = step01 (1-x) := by
  have pos := Real.smoothTransition.pos_denom x
  rw [step_smooth, Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1-x))]
  field_simp
  ring

theorem step_jets (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (g : Fun),
      polynomialArg X R d g → TwoCuts X R D (step01 ∘ g) := by
  obtain ⟨K, m, one, der⟩ := step_bounds
  have smooth : ContDiff ℝ 8 step01 := by
    rw [step_smooth]
    exact Real.smoothTransition.contDiff
  have flip : ContDiff ℝ 8 (fun x => step01 (1-x)) :=
    smooth.comp (contDiff_const.sub contDiff_id)
  have other (i : ℕ) (hi : i ≤ 8) (x : ℝ) :
      |iteratedDeriv i (fun y => step01 (1-y)) x| ≤
        K * (1+|log (step01 (1-x))|)^m * step01 (1-x) := by
    simpa only [iteratedDeriv_comp_const_sub, smul_eq_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul] using der i hi (1-x)
  refine ⟨(d+1)*8+1+m, ?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ)^8), eventually_ge_atTop K] with R hr large
  intro X g h
  refine ⟨relative_chain smooth step_range one der hr large h.2, ?_⟩
  rw [show (fun u => 1-(step01 ∘ g) u) = (fun x => step01 (1-x)) ∘ g from
    funext fun u => step_reflect (g u)]
  exact relative_chain flip (fun _ => step_range _) one other hr large h.2

-- On the positive half-line the derivatives of sqrt are falling
-- factorials times x^(1/2-i). The constants are independent of g.
private def rootCoeff (i : ℕ) := ∏ j ∈ Finset.range i, ((1/2:ℝ)-j)

private def rootDeriv (i : ℕ) (x : ℝ) := rootCoeff i * x^((1/2:ℝ)-i)

private lemma root_rule (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rootDeriv i) (rootDeriv (i+1) x) x := by
  unfold rootDeriv
  simpa only [rootCoeff, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
    ← sub_sub, mul_assoc] using
      (Real.hasDerivAt_rpow_const (p := (1/2:ℝ)-i) (Or.inl hx.ne')).const_mul (rootCoeff i)

private lemma root_size {R x : ℝ} {d i : ℕ} (hr : 1 ≤ R) (hi : i ≤ 8)
    (hc : |rootCoeff i| ≤ R) (low : (R^d)⁻¹ ≤ x) (high : x ≤ R^d) :
    |rootDeriv i x| ≤ R^(1+d+d*8) := by
  have r := one_le_pow₀ (n := d) hr
  have pos : 0 < x := lt_of_lt_of_le (by positivity) low
  have inv : x⁻¹ ≤ R^d := by simpa only [inv_inv] using inv_anti₀ (by positivity) low
  have sq : √x ≤ R^d := (Real.sqrt_le_sqrt high).trans (Real.sqrt_le_self_iff.mpr (.inr r))
  rw [rootDeriv, abs_mul, abs_of_nonneg (Real.rpow_nonneg pos.le _),
    Real.rpow_sub pos, ← Real.sqrt_eq_rpow, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow]
  have powers := (pow_le_pow_left₀ (inv_nonneg.mpr pos.le) inv i).trans (pow_le_pow_right₀ r hi)
  refine (mul_le_mul hc (mul_le_mul sq powers (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add, pow_add, pow_one, pow_mul, mul_assoc]

theorem root_jets (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (g : Fun),
      polynomialArg X R d g → (R^d)⁻¹ ≤ g id → polynomialArg X R D (Real.sqrt ∘ g) := by
  have coeff : ∀ᶠ R : ℝ in atTop, ∀ i ∈ Finset.range 9, |rootCoeff i| ≤ R :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  refine ⟨(d+1)*8+(1+d+d*8), ?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ)^8), coeff] with R hr hc
  intro X g h low
  have r : 1 ≤ R := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hr
  have pos : 0 < g id := lt_of_lt_of_le (by positivity) low
  have rule (i : ℕ) (_ : i < 8) : ∀ᶠ u in 𝓝 (id : Map),
      HasDerivAt (rootDeriv i) (rootDeriv (i+1) (g u)) (g u) :=
    (h.1.eventually (lt_mem_nhds pos)).mono fun _ hu => root_rule i hu
  have high := (le_abs_self _).trans h.2.value
  have size (i : ℕ) (hi : i ≤ 8) := root_size r hi
    (hc i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) low high
  have zero : rootDeriv 0 = Real.sqrt := by
    funext x
    simp [rootDeriv, rootCoeff, Real.sqrt_eq_rpow]
  refine ⟨Real.continuous_sqrt.continuousAt.comp h.1, ?_⟩
  rw [← zero, pow_add]
  exact chain_bound hr rootDeriv rule size 8 0 le_rfl h.2

theorem exp_jets (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (g : Fun),
      Bound X 8 g (R^d) → Bound X 8 (Real.exp ∘ g) (R^D*Real.exp (g id)) := by
  refine ⟨(d+1)*8, ?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ)^8)] with R hr
  intro X g h
  exact chain_bound hr (fun _ => Real.exp) (fun _ _ => .of_forall fun _ => Real.hasDerivAt_exp _)
    (fun _ _ => (abs_of_pos (Real.exp_pos (g id))).le) 8 0 le_rfl h

end Orient.Swap.Jet
