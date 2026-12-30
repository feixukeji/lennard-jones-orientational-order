import LJ.Num.Spectral
import OAI.Analysis.PlanarPacking.KernelDerivative

/-! Soundness of the jets of `H = p_a + K p_{a'}` and of their error and remainder bounds. -/

open Complex Metric
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (b b_pos h h_pos B B_pos Pcoeff Node X u v complexU complexV density
  CardinalData Pmoment basisMoment cardinalSeries K directKernel kernelMoment complexLambda
  complexZ lambda z diskCenter densityBound kernelEnvelope positiveData)

attribute [local irreducible] mkA6 kappaR zetaR

set_option linter.unusedSectionVars false
variable [LJ.Pot] [PotB] [PotOk]

/-! ### Exponential sums -/

/-- `Re ∑_{r<n} m_r (iπ f_r ρ)^k / k! e^{iπ f_r c}`. -/
noncomputable def expSumR (m f : ℕ → ℂ) (n k : ℕ) (c ρ : ℝ) : ℝ :=
  (∑ r ∈ Finset.range n,
    m r * (I * π * f r * ρ) ^ k / (k.factorial : ℂ) * Complex.exp (I * π * f r * c)).re

lemma mem_expJet {mu freq : ℕ → CB} {tab : ℕ → Array CB} {m f : ℕ → ℂ} {n cn rn K k : ℕ}
    (hmu : ∀ r < n, (mu r).Mem (m r)) (hfr : ∀ r < n, (freq r).Mem (f r))
    (htab : ∀ r < n, ∀ j < 23, (aget (tab r) j).Mem (Complex.exp (I * π * f r / 8192) ^ (2 ^ j)))
    (hcn : cn < 2 ^ 22) (hk : k < K) :
    (aget (expJet mu freq tab n cn rn K) k).Mem
      (expSumR m f n k ((cn : ℝ) / 8192) ((rn : ℝ) / 8192)) := by
  unfold expJet expSumR
  dsimp only
  rw [aget_memo _ hk, Complex.re_sum]
  refine mem_sumRB fun r hr => ?_
  rw [aget_memo _ hr]
  have hrho : (RB.ofFrac (rn : ℤ) 8192).Mem ((rn : ℝ) / 8192) := by
    have := RB.mem_ofFrac (rn : ℤ) (q := 8192) (by norm_num)
    simpa only [Int.cast_natCast, Nat.cast_ofNat] using this
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  set c : ℝ := (cn : ℝ) / 8192 with hc
  have hg : ((CB.mulRB (RB.ofFrac (rn : ℤ) 8192) (CB.mulRB piR (freq r))).mulI).Mem
      (I * π * f r * ρ) := by
    have h1 := CB.mem_mulI (CB.mem_mulRB hrho (CB.mem_mulRB mem_piR (hfr r hr)))
    have e : I * ((ρ : ℂ) * ((π : ℂ) * f r)) = I * π * f r * ρ := by ring
    rwa [e] at h1
  have h0 : (mu r * powBits (tab r) 22 0 cn).Mem (m r * Complex.exp (I * π * f r * c)) := by
    have h1 := mem_powBits (tab := tab r) (z := Complex.exp (I * π * f r / 8192)) (len := 23)
      (htab r hr) 22 0 cn (by norm_num) hcn
    have e : Complex.exp (I * π * f r / 8192) ^ (2 ^ 0 * cn) = Complex.exp (I * π * f r * c) := by
      rw [pow_zero, one_mul, exp_base_pow, hc]
      push_cast; rfl
    rw [e] at h1
    exact CB.mem_mul (hmu r hr) h1
  have hk' : k ≤ K - 1 := by omega
  rw [aget_iterArr _ _ hk']
  refine CB.mem_reB ?_
  clear hk hk'
  induction k with
  | zero =>
    simpa [iterFn] using h0
  | succ k ih =>
    rw [iterFn]
    have h := CB.mem_divNat (k := k + 1) (Nat.succ_pos k) (CB.mem_mul ih hg)
    have e : m r * (I * π * f r * ρ) ^ (k + 1) / ((k + 1).factorial : ℂ) *
          Complex.exp (I * π * f r * c) =
        m r * (I * π * f r * ρ) ^ k / (k.factorial : ℂ) * Complex.exp (I * π * f r * c) *
          (I * π * f r * ρ) / ((k + 1 : ℕ) : ℂ) := by
      have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      have h2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      field_simp
    rw [e]; exact h

/-! ### The spectral masses of a pair -/

noncomputable def mS (q : Quad) (p₁ p₂ : CardinalData) (r : ℕ) : ℂ :=
  if r < nPt q then
    if r < 6 * q.nq then massv q p₁ r else (p₁.C : ℂ) * Pp (r - 6 * q.nq)
  else
    (if r - nPt q < 6 * q.nq then massv q p₂ (r - nPt q)
      else (p₂.C : ℂ) * Pp (r - nPt q - 6 * q.nq)) * lambda (tv q (r - nPt q))

noncomputable def fS (q : Quad) (r : ℕ) : ℂ :=
  if r < nPt q then (tv q r : ℂ) else z (tv q (r - nPt q))

section pair

variable {q : Quad} (ok : CtxOk q) {L₁ L₂ : ListD} {p₁ p₂ : CardinalData}

include ok in
lemma mem_muH (r₁ : Rep L₁ p₁) (r₂ : Rep L₂ p₂) {r : ℕ} (hr : r < 2 * nPt q) :
    (muH (mkCtx q) L₁ L₂ (memo (6 * q.nq) (mass (mkCtx q) L₁))
      (memo (6 * q.nq) (mass (mkCtx q) L₂)) r).Mem (mS q p₁ p₂ r) := by
  unfold muH mS
  rw [mkCtx_npt, mkCtx_nq]
  split_ifs with h1 h2 h3
  · rw [aget_memo _ h2]; exact mem_mass ok r₁ h2
  · exact CB.mem_mulRB r₁.C (mem_PcP _)
  · have hp : r - nPt q < nPt q := by omega
    dsimp only
    rw [if_pos h3, aget_memo _ h3]
    exact CB.mem_mul (mem_mass ok r₂ h3) (mem_lam ok hp)
  · have hp : r - nPt q < nPt q := by omega
    dsimp only
    rw [if_neg h3]
    exact CB.mem_mul (CB.mem_mulRB r₂.C (mem_PcP _)) (mem_lam ok hp)

include ok in
lemma mem_freqH {r : ℕ} (hr : r < 2 * nPt q) : (freqH (mkCtx q) r).Mem (fS q r) := by
  unfold freqH fS
  rw [mkCtx_npt]
  split
  · rename_i h1
    exact CB.mem_ofRB (mem_t h1)
  · have hp : r - nPt q < nPt q := by omega
    exact mem_z ok hp

include ok in
lemma mem_tabH {r j : ℕ} (hr : r < 2 * nPt q) (hj : j < 23) :
    (aget (tabH (mkCtx q) r) j).Mem (Complex.exp (I * π * fS q r / 8192) ^ (2 ^ j)) := by
  unfold tabH fS
  rw [mkCtx_npt]
  split
  · rename_i h1
    exact mem_tTab h1 (by omega)
  · have hp : r - nPt q < nPt q := by omega
    exact mem_zTab ok hp (by omega)

/-! ### The exact jet -/

/-- `H^{(k)}(c) ρ^k / k!` for `H = p_{p₁} + K p_{p₂}`. -/
noncomputable def Hex (p₁ p₂ : CardinalData) (k : ℕ) (c ρ : ℝ) : ℝ :=
  (cardinalSeries p₁ k c + K p₂ k c) * ρ ^ k / (k.factorial : ℝ)

/-- The integrand on the `j`-th frequency interval, complexified. -/
noncomputable def integrand (p₁ p₂ : CardinalData) (co₁ co₂ : Coef) (j k : ℕ) (c ρ : ℝ)
    (t : ℂ) : ℂ :=
  (∑ n ∈ Finset.range 139, ((cR p₁ n co₁ : ℂ) * complexU (n0Nat n) j t +
      (dR' p₁ n co₁ : ℂ) * complexV (n0Nat n) j t)) *
      ((I * π * t * ρ) ^ k / (k.factorial : ℂ) * Complex.exp (I * π * t * c)) +
  (∑ n ∈ Finset.range 139, ((cR p₂ n co₂ : ℂ) * complexU (n0Nat n) j t +
      (dR' p₂ n co₂ : ℂ) * complexV (n0Nat n) j t)) *
      (complexLambda t * ((I * π * complexZ t * ρ) ^ k / (k.factorial : ℂ)) *
        Complex.exp (I * π * complexZ t * c))

lemma interval_sub {j : ℕ} (hj : j < 6) :
    diskCenter j - 1 / 12 = (j : ℝ) / 6 ∧ diskCenter j + 1 / 12 = ((j : ℝ) + 1) / 6 := by
  unfold diskCenter; constructor <;> ring

lemma piece_Icc {j : ℕ} (hj : j < 6) {t : ℝ} (ht : t ∈ Set.uIcc ((j : ℝ) / 6) (((j : ℝ) + 1) / 6)) :
    t ∈ Set.Icc (0 : ℝ) 1 := OAI.SharpPlanar.piece_interval hj ht

lemma integral_integrand (co₁ co₂ : Coef) (x₁ : p₁.x = xref co₁) (x₂ : p₂.x = xref co₂)
    {j : ℕ} (hj : j < 6) (k : ℕ) (c ρ : ℝ) :
    (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, integrand p₁ p₂ co₁ co₂ j k c ρ t) =
      ((ρ : ℂ) ^ k / (k.factorial : ℂ)) *
        ((∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, density p₁ j t * directKernel k c t) +
         (∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, density p₂ j t * kernelMoment k c t)) := by
  have hi1 := OAI.SharpPlanar.direct_piece_integrable p₁ k j hj c
  have hi2 := OAI.SharpPlanar.piece_integrable p₂ k j hj c
  rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' := piece_Icc hj ht
  unfold integrand directKernel kernelMoment
  rw [density_rep p₁ co₁ x₁ j ht', density_rep p₂ co₂ x₂ j ht']
  simp only [OAI.SharpPlanar.complexU_real, OAI.SharpPlanar.complexV_real,
    OAI.SharpPlanar.complexLambda_real, OAI.SharpPlanar.complexZ_real]
  rw [mul_pow (I * π * (t : ℂ)), mul_pow (I * π * z t)]
  ring

lemma differentiable_complexU (n j : ℕ) : Differentiable ℂ (complexU n j) := by
  unfold complexU; fun_prop
lemma differentiable_complexV (n j : ℕ) : Differentiable ℂ (complexV n j) := by
  unfold complexV; fun_prop

lemma differentiableAt_integrand (co₁ co₂ : Coef) {j : ℕ} (hj : j < 6) (k : ℕ) (c ρ : ℝ)
    {t : ℂ} (ht : t ∈ closedBall (diskCenter j : ℂ) (1 / 6)) :
    DifferentiableAt ℂ (integrand p₁ p₂ co₁ co₂ j k c ρ) t := by
  have ht' : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6 := by
    rwa [mem_closedBall, dist_eq_norm] at ht
  have hne : t + I * (h : ℂ) ≠ 0 := OAI.SharpPlanar.disk_denominator_ne hj ht'
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast b_pos.ne'
  have hZ : DifferentiableAt ℂ complexZ t := by
    unfold complexZ
    fun_prop (disch := exact hne)
  have hL : DifferentiableAt ℂ complexLambda t := by
    unfold complexLambda
    fun_prop (disch := exact mul_ne_zero hb hne)
  have hS : ∀ (p : CardinalData) (co : Coef), DifferentiableAt ℂ (fun t : ℂ =>
      ∑ n ∈ Finset.range 139, ((cR p n co : ℂ) * complexU (n0Nat n) j t +
        (dR' p n co : ℂ) * complexV (n0Nat n) j t)) t := by
    intro p co
    refine DifferentiableAt.fun_sum fun n _ => ?_
    exact ((differentiable_complexU _ j t).const_mul _).add
      ((differentiable_complexV _ j t).const_mul _)
  unfold integrand
  refine ((hS p₁ co₁).mul ?_).add ((hS p₂ co₂).mul ?_)
  · fun_prop
  · refine (hL.mul ?_).mul ?_
    · exact (((differentiableAt_const _).mul hZ).mul_const _).pow k |>.div_const _
    · exact ((differentiableAt_const _).mul hZ).mul_const _ |>.cexp

/-! ### Size of the integrand -/

lemma exp_le_two_pow {x : ℝ} (n : ℕ) (hx : x ≤ n * (6931471803 / 10000000000)) :
    Real.exp x ≤ 2 ^ n := by
  have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2]
  refine Real.exp_le_exp.mpr (hx.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have := Real.log_two_gt_d9
  linarith

lemma norm_pow_div_factorial_le (w : ℂ) (k : ℕ) (hw : ‖w‖ ≤ 20) (h : k ≤ 1 ∨ ‖w‖ ≤ 341 / 100) :
    ‖w ^ k / (k.factorial : ℂ)‖ ≤ 32 := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  rcases h with h | h
  · interval_cases k
    · simp
    · simp; linarith
  · refine (Real.pow_div_factorial_le_exp ‖w‖ (norm_nonneg w) k).trans ?_
    refine (Real.exp_le_exp.mpr h).trans ?_
    have h5 := exp_le_two_pow (x := 341 / 100) 5 (by norm_num)
    exact h5.trans (by norm_num)

lemma norm_complexU_mul_exp_le (n j : ℕ) (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) (c : ℝ) (hn : n ≤ 276) (hc0 : 0 ≤ c)
    (hc : c ≤ 276) :
    ‖complexU n j t * Complex.exp (I * π * t * c)‖ ≤ 420 * 2 ^ 209 ∧
    ‖complexV n j t * Complex.exp (I * π * t * c)‖ ≤ 420 * 2 ^ 209 := by
  have him := (OAI.SharpPlanar.disk_coordinate_bounds hj ht).2
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have hexp : ‖Complex.exp (-I * π * t * n) * Complex.exp (I * π * t * c)‖ ≤ 2 ^ 209 := by
    rw [← Complex.exp_add, Complex.norm_exp]
    refine exp_le_two_pow 209 ?_
    have e : (-I * π * t * n + I * π * t * c).re = π * t.im * (n - c) := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [e]
    have hn' : (n : ℝ) ≤ 276 := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : |t.im * ((n : ℝ) - c)| ≤ 1 / 6 * 276 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr him) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
        (by norm_num)
    have h2 := (le_abs_self _).trans h1
    have h3 : π * t.im * ((n : ℝ) - c) ≤ π * (1 / 6 * 276) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hπ.le
    refine h3.trans ?_
    push_cast
    linarith
  have hsumU : ‖∑ l ∈ Finset.Icc (j + 1) 6,
      ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n)‖ ≤ 13 / 12 * 10 := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ l ∈ Finset.Icc (j + 1) 6,
        ‖((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n)‖ ≤
          13 / 12 * ‖Pcoeff l‖ := by
      intro l hl
      rw [norm_mul, norm_mul, OAI.SharpPlanar.atom_phase_norm, mul_one]
      exact mul_le_mul_of_nonneg_right
        (OAI.SharpPlanar.disk_frequency_distance hj hl ht) (norm_nonneg _)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (OAI.SharpPlanar.positive_coeff_mass_le j) (by norm_num)
  have hsumV : ‖∑ l ∈ Finset.Icc (j + 1) 6,
      Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n)‖ ≤ 10 := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) (OAI.SharpPlanar.positive_coeff_mass_le j)
    rw [norm_mul, OAI.SharpPlanar.atom_phase_norm, mul_one]
  have hπ2 : π ^ 2 ≤ 10 := by nlinarith
  constructor
  · have e : complexU n j t * Complex.exp (I * π * t * c) =
        (-2 * (π : ℂ) ^ 2) * (Complex.exp (-I * π * t * n) * Complex.exp (I * π * t * c)) *
        ∑ l ∈ Finset.Icc (j + 1) 6,
          ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n) := by
      unfold complexU; ring
    rw [e, norm_mul, norm_mul]
    have h1 : ‖-2 * (π : ℂ) ^ 2‖ ≤ 20 := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
      norm_num; linarith
    refine (mul_le_mul (mul_le_mul h1 hexp (norm_nonneg _) (by norm_num)) hsumU (norm_nonneg _)
      (by positivity)).trans ?_
    have p : (0 : ℝ) < 2 ^ 209 := by positivity
    generalize (2 : ℝ) ^ 209 = T at p ⊢
    nlinarith
  · have e : complexV n j t * Complex.exp (I * π * t * c) =
        (2 * I * π) * (Complex.exp (-I * π * t * n) * Complex.exp (I * π * t * c)) *
        ∑ l ∈ Finset.Icc (j + 1) 6, Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n) := by
      unfold complexV; ring
    rw [e, norm_mul, norm_mul]
    have h1 : ‖2 * I * (π : ℂ)‖ ≤ 7 := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
      norm_num; linarith
    refine (mul_le_mul (mul_le_mul h1 hexp (norm_nonneg _) (by norm_num)) hsumV (norm_nonneg _)
      (by positivity)).trans ?_
    have p : (0 : ℝ) < 2 ^ 209 := by positivity
    generalize (2 : ℝ) ^ 209 = T at p ⊢
    linarith

lemma two_pow_node (n : ℕ) :
    Real.exp (π * n / 6) ≤ 2 ^ ((756 * n + 999) / 1000) := by
  refine exp_le_two_pow _ ?_
  have hπ := Real.pi_lt_d6
  have h1 : 756 * n ≤ 1000 * ((756 * n + 999) / 1000) := by omega
  have h2 : (756 : ℝ) * n ≤ 1000 * (((756 * n + 999) / 1000 : ℕ) : ℝ) := by exact_mod_cast h1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma norm_complexUV_le (n j : ℕ) (hj : j < 6) {t : ℂ}
    (ht : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6) :
    ‖complexU n j t‖ ≤ 420 * 2 ^ ((756 * n + 999) / 1000) ∧
    ‖complexV n j t‖ ≤ 420 * 2 ^ ((756 * n + 999) / 1000) := by
  have him := (OAI.SharpPlanar.disk_coordinate_bounds hj ht).2
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have hexp : ‖Complex.exp (-I * π * t * n)‖ ≤ 2 ^ ((756 * n + 999) / 1000) := by
    rw [Complex.norm_exp]
    refine le_trans (Real.exp_le_exp.mpr ?_) (two_pow_node n)
    have e : (-I * π * t * n).re = π * t.im * n := by simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left him.2 hπ.le) hn0
    linarith
  set T : ℝ := 2 ^ ((756 * n + 999) / 1000) with hT
  have p : 0 < T := by positivity
  have hsumU : ‖∑ l ∈ Finset.Icc (j + 1) 6,
      ((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n)‖ ≤ 13 / 12 * 10 := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ l ∈ Finset.Icc (j + 1) 6,
        ‖((l : ℂ) / 6 - t) * Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n)‖ ≤
          13 / 12 * ‖Pcoeff l‖ := by
      intro l hl
      rw [norm_mul, norm_mul, OAI.SharpPlanar.atom_phase_norm, mul_one]
      exact mul_le_mul_of_nonneg_right
        (OAI.SharpPlanar.disk_frequency_distance hj hl ht) (norm_nonneg _)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (OAI.SharpPlanar.positive_coeff_mass_le j) (by norm_num)
  have hsumV : ‖∑ l ∈ Finset.Icc (j + 1) 6,
      Pcoeff l * Complex.exp (I * π * (l : ℂ) / 6 * n)‖ ≤ 10 := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) (OAI.SharpPlanar.positive_coeff_mass_le j)
    rw [norm_mul, OAI.SharpPlanar.atom_phase_norm, mul_one]
  have hπ2 : π ^ 2 ≤ 10 := by nlinarith
  constructor
  · unfold complexU
    rw [norm_mul, norm_mul]
    have h1 : ‖-2 * (π : ℂ) ^ 2‖ ≤ 20 := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
      norm_num; linarith
    refine (mul_le_mul (mul_le_mul h1 hexp (norm_nonneg _) (by norm_num)) hsumU (norm_nonneg _)
      (by positivity)).trans ?_
    nlinarith
  · unfold complexV
    rw [norm_mul, norm_mul]
    have h1 : ‖2 * I * (π : ℂ)‖ ≤ 7 := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
      norm_num; linarith
    refine (mul_le_mul (mul_le_mul h1 hexp (norm_nonneg _) (by norm_num)) hsumV (norm_nonneg _)
      (by positivity)).trans ?_
    nlinarith

/-- Size conditions on a coefficient list. -/
structure NormOk (p : CardinalData) (co : Coef) : Prop where
  plain : ∑ n ∈ Finset.range 139, (|cR p n co| + |dR' p n co|) ≤ 32
  weighted : ∑ n ∈ Finset.range 139,
    (|cR p n co| + |dR' p n co|) * 2 ^ ((756 * n0Nat n + 999) / 1000) ≤ 2 ^ 151

lemma norm_integrand_le (co₁ co₂ : Coef) (h₁ : NormOk p₁ co₁) (h₂ : NormOk p₂ co₂)
    {j : ℕ} (hj : j < 6) (k : ℕ) {c ρ : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 276) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1) (hk : k ≤ 1 ∨ ρ ≤ 1 / 8) {t : ℂ}
    (ht : t ∈ closedBall (diskCenter j : ℂ) (1 / 6)) :
    ‖integrand p₁ p₂ co₁ co₂ j k c ρ t‖ ≤ 2 ^ 271 := by
  have ht' : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6 := by
    rwa [mem_closedBall, dist_eq_norm] at ht
  have hco := OAI.SharpPlanar.disk_coordinate_bounds hj ht'
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have hZ := (OAI.SharpPlanar.disk_z_bound hj ht').le
  have hZi := (OAI.SharpPlanar.disk_z_imaginary_simple hj ht').le
  have hL := (OAI.SharpPlanar.disk_lambda_bound hj ht').le
  have hnρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
  have hnπ : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  -- the two monomials
  have hw1 : ‖(I * π * t * ρ) ^ k / (k.factorial : ℂ)‖ ≤ 32 := by
    have e : ‖I * π * t * ρ‖ = π * ‖t‖ * ρ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hnπ, hnρ]
    have b1 : π * ‖t‖ * ρ ≤ 341 / 100 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hco.1 hπ.le) hρ hρ0 (by positivity)
      nlinarith
    refine norm_pow_div_factorial_le _ _ ?_ (Or.inr ?_) <;> rw [e] <;> linarith
  have hw2 : ‖(I * π * complexZ t * ρ) ^ k / (k.factorial : ℂ)‖ ≤ 32 := by
    have e : ‖I * π * complexZ t * ρ‖ = π * ‖complexZ t‖ * ρ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hnπ, hnρ]
    have b0 : π * ‖complexZ t‖ ≤ 1949 / 100 := by
      have := mul_le_mul_of_nonneg_left hZ hπ.le
      nlinarith
    have b1 : π * ‖complexZ t‖ * ρ ≤ 20 :=
      (mul_le_of_le_one_right (by positivity) hρ).trans (b0.trans (by norm_num))
    refine norm_pow_div_factorial_le _ _ (e ▸ b1) ?_
    rcases hk with hk | hk
    · exact Or.inl hk
    · refine Or.inr (e ▸ ?_)
      have := mul_le_mul b0 hk hρ0 (by norm_num)
      linarith
  have hez : ‖Complex.exp (I * π * complexZ t * c)‖ ≤ 2 ^ 102 := by
    rw [Complex.norm_exp]
    refine exp_le_two_pow 102 ?_
    have e : (I * π * complexZ t * c).re = π * (-(complexZ t).im) * c := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    have h1 : -(complexZ t).im ≤ 81 / 1000 := by linarith
    have h2 : π * -(complexZ t).im * c ≤ π * (81 / 1000) * 276 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hπ.le) hc0).trans ?_
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    refine h2.trans ?_
    push_cast
    linarith
  -- first part
  have part1 : ‖(∑ n ∈ Finset.range 139, ((cR p₁ n co₁ : ℂ) * complexU (n0Nat n) j t +
        (dR' p₁ n co₁ : ℂ) * complexV (n0Nat n) j t)) *
      ((I * π * t * ρ) ^ k / (k.factorial : ℂ) * Complex.exp (I * π * t * c))‖ ≤ 2 ^ 228 := by
    have e : (∑ n ∈ Finset.range 139, ((cR p₁ n co₁ : ℂ) * complexU (n0Nat n) j t +
          (dR' p₁ n co₁ : ℂ) * complexV (n0Nat n) j t)) *
        ((I * π * t * ρ) ^ k / (k.factorial : ℂ) * Complex.exp (I * π * t * c)) =
        (∑ n ∈ Finset.range 139,
          ((cR p₁ n co₁ : ℂ) * (complexU (n0Nat n) j t * Complex.exp (I * π * t * c)) +
           (dR' p₁ n co₁ : ℂ) * (complexV (n0Nat n) j t * Complex.exp (I * π * t * c)))) *
        ((I * π * t * ρ) ^ k / (k.factorial : ℂ)) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e, norm_mul]
    have hs : ‖∑ n ∈ Finset.range 139,
          ((cR p₁ n co₁ : ℂ) * (complexU (n0Nat n) j t * Complex.exp (I * π * t * c)) +
           (dR' p₁ n co₁ : ℂ) * (complexV (n0Nat n) j t * Complex.exp (I * π * t * c)))‖ ≤
        32 * (420 * 2 ^ 209) := by
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ n ∈ Finset.range 139,
          ‖(cR p₁ n co₁ : ℂ) * (complexU (n0Nat n) j t * Complex.exp (I * π * t * c)) +
           (dR' p₁ n co₁ : ℂ) * (complexV (n0Nat n) j t * Complex.exp (I * π * t * c))‖ ≤
          (|cR p₁ n co₁| + |dR' p₁ n co₁|) * (420 * 2 ^ 209) := by
        intro n hn
        have h := norm_complexU_mul_exp_le (n0Nat n) j hj ht' c
          (n0Nat_le n (Finset.mem_range.mp hn)) hc0 hc
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (cR p₁ n co₁ : ℂ), norm_mul (dR' p₁ n co₁ : ℂ), Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
      refine (Finset.sum_le_sum hb).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right h₁.plain (by positivity)
    refine (mul_le_mul hs hw1 (norm_nonneg _) (by positivity)).trans ?_
    have e2 : (2 : ℝ) ^ 228 = 2 ^ 209 * 2 ^ 19 := by rw [← pow_add]
    rw [e2]
    have p : (0 : ℝ) < 2 ^ 209 := by positivity
    generalize (2 : ℝ) ^ 209 = T at p ⊢
    linarith
  have part2 : ‖(∑ n ∈ Finset.range 139, ((cR p₂ n co₂ : ℂ) * complexU (n0Nat n) j t +
        (dR' p₂ n co₂ : ℂ) * complexV (n0Nat n) j t)) *
      (complexLambda t * ((I * π * complexZ t * ρ) ^ k / (k.factorial : ℂ)) *
        Complex.exp (I * π * complexZ t * c))‖ ≤ 2 ^ 270 := by
    have hs : ‖∑ n ∈ Finset.range 139, ((cR p₂ n co₂ : ℂ) * complexU (n0Nat n) j t +
          (dR' p₂ n co₂ : ℂ) * complexV (n0Nat n) j t)‖ ≤ 420 * 2 ^ 151 := by
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ n ∈ Finset.range 139,
          ‖(cR p₂ n co₂ : ℂ) * complexU (n0Nat n) j t +
            (dR' p₂ n co₂ : ℂ) * complexV (n0Nat n) j t‖ ≤
          (|cR p₂ n co₂| + |dR' p₂ n co₂|) * 2 ^ ((756 * n0Nat n + 999) / 1000) * 420 := by
        intro n _
        have h := norm_complexUV_le (n0Nat n) j hj ht'
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        refine (add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))).trans (le_of_eq ?_)
        ring
      refine (Finset.sum_le_sum hb).trans ?_
      rw [← Finset.sum_mul, mul_comm (420 : ℝ)]
      exact mul_le_mul_of_nonneg_right h₂.weighted (by norm_num)
    have hm : ‖complexLambda t * ((I * π * complexZ t * ρ) ^ k / (k.factorial : ℂ)) *
        Complex.exp (I * π * complexZ t * c)‖ ≤ 5 * 32 * 2 ^ 102 := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hL hw2 (norm_nonneg _) (by norm_num)) hez (norm_nonneg _)
        (by norm_num)
    rw [norm_mul]
    refine (mul_le_mul hs hm (norm_nonneg _) (by positivity)).trans ?_
    have e2 : (2 : ℝ) ^ 270 = 2 ^ 151 * 2 ^ 102 * 2 ^ 17 := by rw [← pow_add, ← pow_add]
    rw [e2]
    have p : (0 : ℝ) < 2 ^ 151 := by positivity
    have p' : (0 : ℝ) < 2 ^ 102 := by positivity
    generalize (2 : ℝ) ^ 151 = T at p ⊢
    generalize (2 : ℝ) ^ 102 = T' at p' ⊢
    have := mul_pos p p'
    nlinarith
  unfold integrand
  refine (norm_add_le _ _).trans ((add_le_add part1 part2).trans ?_)
  have e1 : (2 : ℝ) ^ 271 = 2 ^ 270 + 2 ^ 270 := by rw [pow_succ]; ring
  rw [e1]
  exact add_le_add (pow_le_pow_right₀ (by norm_num) (by norm_num)) le_rfl

/-! ### Quadrature of `H` -/

lemma sum_range_split6 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.range (6 * 180), f r =
      ∑ j ∈ Finset.range 6, ∑ i ∈ Finset.range 180, f (180 * j + i) := by
  have key : ∀ n, ∑ r ∈ Finset.range (180 * n), f r =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range 180, f (180 * j + i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_add]
  exact key 6

include ok in
lemma quad_point {j i : ℕ} (hj : j < 6) (hi : i < 180) :
    wv q (180 * j + i) = qw q i / 12 ∧ tv q (180 * j + i) = diskCenter j + qx q i / 12 ∧
    (180 * j + i) / q.nq = j ∧ 180 * j + i < 6 * q.nq := by
  have hn := ok.quad.nq
  have h1 : (180 * j + i) / q.nq = j := by rw [hn]; omega
  have h2 : (180 * j + i) % q.nq = i := by rw [hn]; omega
  have h3 : 180 * j + i < 6 * q.nq := by rw [hn]; omega
  refine ⟨by rw [wv, h2], ?_, h1, h3⟩
  unfold tv diskCenter
  rw [if_pos h3, h1, h2]
  push_cast; ring

/-- Atoms of the direct part. -/
lemma Pmoment_eq_atoms (k : ℕ) (c : ℝ) :
    Pmoment k c = (∑ l ∈ Finset.range 7,
      Pp l * (I * π * ((l : ℝ) / 6 : ℝ)) ^ k *
        Complex.exp (I * π * ((l : ℝ) / 6 : ℝ) * c)).re := by
  unfold Pmoment
  congr 1
  rw [Finset.sum_range_succ']
  have e : Finset.Icc (1 : ℕ) 6 = Finset.Ico 1 7 := by decide
  rw [add_comm (∑ l ∈ Finset.range 6, _), e, Finset.sum_Ico_eq_sum_range]
  simp [Pp, add_comm]

lemma atomsK_eq (k : ℕ) (c : ℝ) :
    Pcoeff 0 * kernelMoment k c 0 +
      ∑ l ∈ Finset.Icc 1 6, 2 * Pcoeff l * kernelMoment k c ((l : ℝ) / 6) =
    ∑ l ∈ Finset.range 7, Pp l * kernelMoment k c ((l : ℝ) / 6) := by
  rw [Finset.sum_range_succ']
  have e : Finset.Icc (1 : ℕ) 6 = Finset.Ico 1 7 := by decide
  rw [add_comm (∑ l ∈ Finset.range 6, _), e, Finset.sum_Ico_eq_sum_range]
  simp [Pp, add_comm]

include ok in
/-- The quadrature representation of the exact jet. -/
lemma Hex_sub_expSum (co₁ co₂ : Coef) (x₁ : p₁.x = xref co₁) (x₂ : p₂.x = xref co₂)
    (h₁ : NormOk p₁ co₁) (h₂ : NormOk p₂ co₂) (k : ℕ) {c ρ : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 276)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hk : k ≤ 1 ∨ ρ ≤ 1 / 8) :
    |Hex p₁ p₂ k c ρ - expSumR (mS q p₁ p₂) (fS q) (2 * nPt q) k c ρ| * 2 ^ 80 ≤ 1 := by
  set F : ℕ → ℂ → ℂ := fun j => integrand p₁ p₂ co₁ co₂ j k c ρ with hF
  set Qj : ℕ → ℂ := fun j => ∑ i ∈ Finset.range 180,
    ((qw q i / 12 : ℝ) : ℂ) * F j ((diskCenter j + qx q i / 12 : ℝ) : ℂ) with hQ
  have herr : ∀ j ∈ Finset.range 6,
      ‖(∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, F j t) - Qj j‖ ≤ 2 ^ 271 * (2 ^ 360)⁻¹ := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨e1, e2⟩ := interval_sub hj'
    have h := quad_piece ok.quad (f := F j) (c := diskCenter j) (M := 2 ^ 271)
      (fun t ht => differentiableAt_integrand co₁ co₂ hj' k c ρ ht)
      (fun t ht => norm_integrand_le co₁ co₂ h₁ h₂ hj' k hc0 hc hρ0 hρ hk ht)
    rwa [e1, e2] at h
  -- exact value as integrals plus atoms
  set A : ℂ := ((ρ : ℂ) ^ k / (k.factorial : ℂ)) *
    ((p₂.C : ℂ) * ∑ l ∈ Finset.range 7, Pp l * kernelMoment k c ((l : ℝ) / 6)) with hA
  set Ad : ℂ := ((ρ : ℂ) ^ k / (k.factorial : ℂ)) *
    ((p₁.C : ℂ) * ∑ l ∈ Finset.range 7, Pp l * (I * π * ((l : ℝ) / 6 : ℝ)) ^ k *
        Complex.exp (I * π * ((l : ℝ) / 6 : ℝ) * c)) with hAd
  have hex : Hex p₁ p₂ k c ρ =
      (Ad + A + ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, F j t).re := by
    have hI : (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, F j t) =
        ((ρ : ℂ) ^ k / (k.factorial : ℂ)) *
          ((∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
              density p₁ j t * directKernel k c t) +
           (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
              density p₂ j t * kernelMoment k c t)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj =>
        integral_integrand co₁ co₂ x₁ x₂ (Finset.mem_range.mp hj) k c ρ
    have hreal : ((ρ : ℂ) ^ k / (k.factorial : ℂ)) = ((ρ ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have hdir : cardinalSeries p₁ k c = p₁.C * Pmoment k c +
        (∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density p₁ j t * directKernel k c t).re := by
      rw [OAI.SharpPlanar.directDensity_series]
      unfold cardinalSeries; ring
    have hker : K p₂ k c = ((p₂.C : ℂ) * (∑ l ∈ Finset.range 7,
          Pp l * kernelMoment k c ((l : ℝ) / 6)) +
        ∑ j ∈ Finset.range 6, ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6,
          density p₂ j t * kernelMoment k c t).re := by
      unfold K; rw [atomsK_eq]
    rw [hI, hA, hAd, hreal]
    unfold Hex
    rw [hdir, hker, Pmoment_eq_atoms]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    ring
  have hsum : expSumR (mS q p₁ p₂) (fS q) (2 * nPt q) k c ρ =
      (Ad + A + ∑ j ∈ Finset.range 6, Qj j).re := by
    unfold expSumR
    congr 1
    have hn := ok.quad.nq
    have hN : nPt q = 6 * 180 + 7 := by rw [nPt, hn]
    rw [two_mul, Finset.sum_range_add]
    set g : ℕ → ℂ := fun r => mS q p₁ p₂ r * (I * π * fS q r * ρ) ^ k / (k.factorial : ℂ) *
      Complex.exp (I * π * fS q r * c) with hg
    change (∑ r ∈ Finset.range (nPt q), g r) + ∑ r ∈ Finset.range (nPt q), g (nPt q + r) = _
    have hsplit : ∀ G : ℕ → ℂ, ∑ r ∈ Finset.range (nPt q), G r =
        (∑ j ∈ Finset.range 6, ∑ i ∈ Finset.range 180, G (180 * j + i)) +
        ∑ l ∈ Finset.range 7, G (6 * 180 + l) := by
      intro G
      rw [hN, Finset.sum_range_add, sum_range_split6]
    rw [hsplit g, hsplit (fun r => g (nPt q + r))]
    have hdq : ∀ j ∈ Finset.range 6,
        (∑ i ∈ Finset.range 180, g (180 * j + i)) +
        (∑ i ∈ Finset.range 180, g (nPt q + (180 * j + i))) = Qj j := by
      intro j hj
      rw [← Finset.sum_add_distrib, hQ]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hw, ht, hdiv, hlt⟩ := quad_point ok (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)
      have hlt' : 180 * j + i < nPt q := by unfold nPt; omega
      have hnl : ¬ nPt q + (180 * j + i) < nPt q := by omega
      have hsub : nPt q + (180 * j + i) - nPt q = 180 * j + i := by omega
      have htI := tv_mem_Icc ok hlt
      simp only [hg, mS, fS, if_pos hlt', if_pos hlt, if_neg hnl, hsub, massv, hdiv, hF,
        integrand]
      rw [← ht, hw, density_rep p₁ co₁ x₁ j htI, density_rep p₂ co₂ x₂ j htI]
      simp only [OAI.SharpPlanar.complexU_real, OAI.SharpPlanar.complexV_real,
        OAI.SharpPlanar.complexLambda_real, OAI.SharpPlanar.complexZ_real]
      ring
    have had : (∑ l ∈ Finset.range 7, g (6 * 180 + l)) = Ad := by
      rw [hAd, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      have h6 : 6 * q.nq = 6 * 180 := by rw [hn]
      have hlt : 6 * 180 + l < nPt q := by omega
      have hnl : ¬ 6 * 180 + l < 6 * q.nq := by omega
      have hsub : 6 * 180 + l - 6 * q.nq = l := by omega
      have htv : tv q (6 * 180 + l) = (l : ℝ) / 6 := by
        unfold tv; rw [if_neg hnl, hsub]
      simp only [hg, mS, fS, if_pos hlt, if_neg hnl, hsub, htv]
      rw [mul_pow (I * π * (((l : ℝ) / 6 : ℝ) : ℂ))]
      ring
    have ha : (∑ l ∈ Finset.range 7, g (nPt q + (6 * 180 + l))) = A := by
      rw [hA, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      have h6 : 6 * q.nq = 6 * 180 := by rw [hn]
      have hnl0 : ¬ nPt q + (6 * 180 + l) < nPt q := by omega
      have hsub0 : nPt q + (6 * 180 + l) - nPt q = 6 * 180 + l := by omega
      have hnl : ¬ 6 * 180 + l < 6 * q.nq := by omega
      have hsub : 6 * 180 + l - 6 * q.nq = l := by omega
      have htv : tv q (6 * 180 + l) = (l : ℝ) / 6 := by
        unfold tv; rw [if_neg hnl, hsub]
      simp only [hg, mS, fS, if_neg hnl0, hsub0, if_neg hnl, hsub, htv]
      unfold kernelMoment
      rw [mul_pow (I * π * z ((l : ℝ) / 6))]
      ring
    rw [had, ha, ← Finset.sum_congr rfl hdq, Finset.sum_add_distrib]
    ring
  have hsub : Hex p₁ p₂ k c ρ - expSumR (mS q p₁ p₂) (fS q) (2 * nPt q) k c ρ =
      (∑ j ∈ Finset.range 6,
        ((∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, F j t) - Qj j)).re := by
    rw [hex, hsum, ← Complex.sub_re, Finset.sum_sub_distrib]
    congr 1; ring
  rw [hsub]
  have htot : ‖∑ j ∈ Finset.range 6,
      ((∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, F j t) - Qj j)‖ ≤ 6 * (2 ^ 271 * (2 ^ 360)⁻¹) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum herr).trans (le_of_eq ?_))
    simp
  refine le_trans (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans htot)
    (by positivity)) ?_
  have e : (6 : ℝ) * (2 ^ 271 * (2 ^ 360)⁻¹) * 2 ^ 80 = 6 / 2 ^ 9 := by
    have h360 : (2 : ℝ) ^ 360 = 2 ^ 271 * 2 ^ 80 * 2 ^ 9 := by rw [← pow_add, ← pow_add]
    rw [h360]; field_simp
  rw [e]; norm_num

include ok in
theorem mem_hJet (r₁ : Rep L₁ p₁) (r₂ : Rep L₂ p₂) (h₁ : NormOk p₁ L₁.co)
    (h₂ : NormOk p₂ L₂.co) {cn rn K k : ℕ} (hcn : cn ≤ 276 * 8192) (hrn : rn ≤ 8192)
    (hk : k < K) (hk1 : k ≤ 1 ∨ rn ≤ 1024) :
    (aget (hJet (mkCtx q) (memo (2 * nPt q) (muH (mkCtx q) L₁ L₂
      (memo (6 * q.nq) (mass (mkCtx q) L₁)) (memo (6 * q.nq) (mass (mkCtx q) L₂))))
      cn rn K) k).Mem (Hex p₁ p₂ k ((cn : ℝ) / 8192) ((rn : ℝ) / 8192)) := by
  set mu := memo (2 * nPt q) (muH (mkCtx q) L₁ L₂
    (memo (6 * q.nq) (mass (mkCtx q) L₁)) (memo (6 * q.nq) (mass (mkCtx q) L₂))) with hmu
  unfold hJet
  dsimp only
  rw [aget_memo _ hk, mkCtx_npt]
  have h := mem_expJet (mu := aget mu) (freq := freqH (mkCtx q)) (tab := tabH (mkCtx q))
    (m := mS q p₁ p₂) (f := fS q) (n := 2 * nPt q) (cn := cn) (rn := rn) (K := K) (k := k)
    (fun r hr => by rw [hmu, aget_memo _ hr]; exact mem_muH ok r₁ r₂ hr)
    (fun r hr => mem_freqH ok hr) (fun r hr j hj => mem_tabH ok hr hj)
    (by omega) hk
  refine RB.mem_widen 1 h ?_
  have hc : ((cn : ℝ) / 8192) ≤ 276 := by
    rw [div_le_iff₀ (by norm_num)]
    have : (cn : ℝ) ≤ ((276 * 8192 : ℕ) : ℝ) := by exact_mod_cast hcn
    push_cast at this
    linarith
  have hρ : ((rn : ℝ) / 8192) ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hrn
  have hk' : k ≤ 1 ∨ (rn : ℝ) / 8192 ≤ 1 / 8 := by
    rcases hk1 with hk1 | hk1
    · exact Or.inl hk1
    · refine Or.inr ?_
      rw [div_le_iff₀ (by norm_num)]
      have : (rn : ℝ) ≤ 1024 := by exact_mod_cast hk1
      linarith
  have := Hex_sub_expSum ok L₁.co L₂.co r₁.x r₂.x h₁ h₂ k (c := (cn : ℝ) / 8192)
    (ρ := (rn : ℝ) / 8192) (by positivity) hc (by positivity) hρ hk'
  simpa using this

end pair

end LJCheck
