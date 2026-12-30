import LJExp.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Local counts in Gibbs states

The weighted counts `T_i = ∑_j K_{i-j} n_j` are finite almost surely, and `E exp(θ β T_i^{p₀})` is
at most `C e^{Cβ}`, `p₀ = 1 + m/2`, uniformly in `i`, in the Gibbs state, in `β > 0` and in `μ` in a
bounded set.  This contains the bound `eq:counts` of the paper.

The proof uses the excesses `Z_i = (n_i - K - ε T_i)₊`.  They have exponential moments by the
conditional distribution in one cell, and `T_i ≤ 2 ∑_j K_{i-j} Z_j + 2 K ∑_j K_j` because
`T_i < ∞` and `K * K ≤ C K`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

variable {m n β μ : ℝ} {P : Measure Config}

/-! ### The normalising integral and conditional expectations -/

lemma gWeight_zero (m n β μ : ℝ) (ξ : Config) (x : Fin 0 → Plane) : gWeight m n β μ ξ x = 1 := by
  simp [gWeight, Gen.energy]

lemma partG_ge (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) :
    ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) ≤ partG m n β μ Λ ξ := by
  unfold partG poissonInt
  refine le_mul_of_one_le_right zero_le ?_
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  simp only [gWeight_zero]
  rw [setLIntegral_one, Measure.volume_pi_eq_dirac]
  simp

lemma partG_ne_zero (m n β μ : ℝ) (Λ : Set Plane) (ξ : Config) : partG m n β μ Λ ξ ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) (partG_ge m n β μ Λ ξ))

/-- The Poisson process has mass one. -/
lemma poissonInt_one {Λ : Set Plane} (hΛ : volume Λ ≠ ⊤) : poissonInt Λ (fun _ _ => 1) = 1 := by
  unfold poissonInt
  set v := (volume Λ).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have h : ∀ N : ℕ, (N.factorial : ℝ≥0∞)⁻¹ * ∫⁻ _ in univ.pi (fun _ : Fin N => Λ), 1 =
      ENNReal.ofReal (v ^ N / N.factorial) := by
    intro N
    rw [setLIntegral_one, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_toReal hΛ, ← hv, ← ENNReal.ofReal_pow hv0,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
  simp only [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) (Real.summable_pow_div_factorial v),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have e : ∑' N : ℕ, v ^ N / N.factorial = Real.exp v := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [e, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]

lemma poissonInt_add_const {Λ : Set Plane} (f : ∀ N : ℕ, (Fin N → Plane) → ℝ≥0∞) (B : ℝ≥0∞) :
    poissonInt Λ (fun N x => f N x + B) = poissonInt Λ f + poissonInt Λ (fun _ _ => B) := by
  unfold poissonInt
  rw [← mul_add, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun N => ?_
  rw [lintegral_add_right _ measurable_const, mul_add]

/-- The DLR equation in the square with corner `z` and side `s`. -/
def DLRat (m n β μ : ℝ) (P : Measure Config) (z : Plane) (s : ℝ) : Prop :=
  ∀ f : Config → ℝ≥0∞, Measurable f →
    ∫⁻ S, f S ∂P = ∫⁻ S, (partG m n β μ (Local.square z s) (S.out (Local.square z s)))⁻¹ *
      poissonInt (Local.square z s) (fun _ x =>
        gWeight m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x)) ∂P

/-- What the bounds for the counts use.  This holds for Gibbs states, and also for the finite volume
distributions in a union of cells. -/
structure IsLocal (m n β μ : ℝ) (P : Measure Config) : Prop where
  prob : IsProbabilityMeasure P
  tf : ∀ i, ∀ᵐ S ∂P, Tf n S i ≠ ⊤
  cell : ∀ i, (∀ᵐ S ∂P, cnt S i = 0) ∨ DLRat m n β μ P (intPt i) 1

/-- A bound for expectations from a pointwise bound in the conditional integral. -/
theorem dlr_bound (hprob : IsProbabilityMeasure P) {z : Plane} {s : ℝ} (hs : 0 < s)
    (hd : DLRat m n β μ P z s) {f : Config → ℝ≥0∞} (hf : Measurable f) {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (h : ∀ S : Config, ∀ N, ∀ᵐ x : Fin N → Plane, (∀ i, x i ∈ Local.square z s) →
      gWeight m n β μ (S.out (Local.square z s)) x * f ((S.out (Local.square z s)).add x) ≤
        A * gWeight m n β μ (S.out (Local.square z s)) x + B) :
    ∫⁻ S, f S ∂P ≤ A + B * ENNReal.ofReal (Real.exp (s ^ 2)) := by
  have hv : volume (Local.square z s) ≠ ⊤ := by
    rw [volume_square z hs.le]; exact ENNReal.ofReal_ne_top
  rw [hd f hf]
  refine (lintegral_mono fun S => ?_).trans
    (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]) :
      ∫⁻ _, (A + B * ENNReal.ofReal (Real.exp (s ^ 2))) ∂P ≤ _)
  set ξ := S.out (Local.square z s) with hξ
  have h1 : poissonInt (Local.square z s) (fun _ x => gWeight m n β μ ξ x * f (ξ.add x)) ≤
      A * partG m n β μ (Local.square z s) ξ + B := by
    refine (poissonInt_mono_ae (measurableSet_square z s) (h S)).trans (le_of_eq ?_)
    rw [poissonInt_add_const (fun N x => A * gWeight m n β μ ξ x), poissonInt_const_mul hA]
    have := poissonInt_const_mul (Λ := Local.square z s) hB (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this, poissonInt_one hv, mul_one]
    rfl
  have h2 : (partG m n β μ (Local.square z s) ξ)⁻¹ ≤ ENNReal.ofReal (Real.exp (s ^ 2)) := by
    have := ENNReal.inv_le_inv.mpr (partG_ge m n β μ (Local.square z s) ξ)
    rwa [volume_square z hs.le, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv] at this
  calc _ ≤ (partG m n β μ (Local.square z s) ξ)⁻¹ *
        (A * partG m n β μ (Local.square z s) ξ + B) := mul_le_mul_right h1 _
    _ = A * ((partG m n β μ (Local.square z s) ξ)⁻¹ * partG m n β μ (Local.square z s) ξ) +
        B * (partG m n β μ (Local.square z s) ξ)⁻¹ := by ring
    _ ≤ A * 1 + B * ENNReal.ofReal (Real.exp (s ^ 2)) :=
        add_le_add (mul_le_mul_right (ENNReal.inv_mul_le_one _) _) (mul_le_mul_right h2 _)
    _ = _ := by rw [mul_one]

/-! ### Finiteness of the weighted counts -/

lemma Tf_le_out (n : ℝ) (S : Config) (i : ℤ × ℤ) :
    Tf n S i ≤ Tf n (S.out (cell i)) i + cnt S i := by
  classical
  have h : ∀ j, kw n (i - j) * cnt S j ≤
      kw n (i - j) * cnt (S.out (cell i)) j + if j = i then cnt S i else 0 := by
    intro j
    rw [cnt_out]
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl, if_pos rfl, sub_self, kw_zero, one_mul]; exact le_add_self
    · rw [if_neg hj, if_neg hj, add_zero]
  refine (ENNReal.tsum_le_tsum h).trans (le_of_eq ?_)
  rw [ENNReal.tsum_add, tsum_ite_eq]
  rfl

/-- In a Gibbs state all weighted counts are finite. -/
theorem Tf_ne_top (hn : 2 < n) (hm : n < m) (hP : IsGibbs m n β μ P) (i : ℤ × ℤ) :
    ∀ᵐ S ∂P, Tf n S i ≠ ⊤ := by
  filter_upwards [hP.fin (intPt i) 1 one_pos] with S hS hT
  refine hS ?_
  set ξ := S.out (Local.square (intPt i) 1) with hξ
  have hTξ : Tf n ξ i = ⊤ := by
    have h := Tf_le_out n S i
    rw [hT, top_le_iff, ENNReal.add_eq_top] at h
    exact h.resolve_right (cnt_ne_top S i)
  have hw : ∀ x ∈ univ.pi (fun _ : Fin 1 => Local.square (intPt i) 1),
      (⊤ : ℝ≥0∞) ≤ gWeight m n β μ ξ x := by
    intro x hx
    have hx0 : x 0 ∈ cell i := hx 0 (mem_univ 0)
    have h1 := Tf_le_nb (by linarith : (0 : ℝ) ≤ n) ξ hx0
    rw [hTξ, top_le_iff, ENNReal.mul_eq_top] at h1
    have h2 : nb n ξ (x 0) = ⊤ := by
      rcases h1 with h1 | h1
      · exact h1.2
      · exact absurd h1.1 ENNReal.ofReal_ne_top
    unfold gWeight
    rw [if_neg]
    intro h
    exact (summable_iff hn hm ξ (x 0)).mp (h 0) h2
  have h1 : ∫⁻ x in univ.pi (fun _ : Fin 1 => Local.square (intPt i) 1), gWeight m n β μ ξ x = ⊤ := by
    refine top_le_iff.mp (le_trans (le_of_eq ?_) (setLIntegral_mono'
      (MeasurableSet.univ_pi fun _ => measurableSet_square _ _) hw))
    rw [setLIntegral_const, volume_pi_pi]
    simp [volume_square]
  unfold partG poissonInt
  have h2 : ∑' N : ℕ, (N.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x in univ.pi (fun _ : Fin N => Local.square (intPt i) 1), gWeight m n β μ ξ x = ⊤ := by
    refine top_le_iff.mp (le_trans (le_of_eq ?_) (ENNReal.le_tsum 1))
    rw [h1]; simp
  rw [h2]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

lemma IsGibbs.isLocal (hn : 2 < n) (hm : n < m) (hP : IsGibbs m n β μ P) : IsLocal m n β μ P :=
  ⟨hP.prob, Tf_ne_top hn hm hP, fun i => Or.inr fun f hf => hP.dlr (intPt i) 1 one_pos f hf⟩

/-! ### The conditional distribution in one cell -/

/-- The Boltzmann factor in a unit cell. -/
theorem weight_le (hn : 2 < n) (hm : n < m) : ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
    ∀ (β μ : ℝ), 0 ≤ β → ∀ (ξ : Config) (i : ℤ × ℤ), Tf n ξ i ≠ ⊤ → ∀ (N : ℕ) (x : Fin N → Plane),
      Function.Injective x → (∀ k, x k ∈ cell i) →
      gWeight m n β μ ξ x ≤ ENNReal.ofReal (Real.exp (-β * (c * (N : ℝ) ^ (1 + m / 2) -
        D * (N : ℝ) ^ 2 - D * (Tf n ξ i).toReal * N - μ * N))) := by
  obtain ⟨c, C, hc, hC, hE⟩ := super_cell hn hm
  obtain ⟨D, hD, hD1, -⟩ := V_bounds hn hm
  have hn0 : (0 : ℝ) ≤ n := by linarith
  refine ⟨c, C + D * 5 ^ n, hc, by positivity, fun β μ hβ ξ i hT N x hxi hx => ?_⟩
  have h5 : (0 : ℝ) < 5 ^ n := by positivity
  have hb : ENNReal.ofReal (5 ^ n) * Tf n ξ i ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT
  have hnb : ∀ k, nb n ξ (x k) ≤ ENNReal.ofReal (5 ^ n) * Tf n ξ i := fun k => nb_le_Tf hn0 ξ (hx k)
  have hnt : ∀ k, nb n ξ (x k) ≠ ⊤ := fun k => ne_top_of_le_ne_top hb (hnb k)
  unfold gWeight
  rw [if_pos fun k => (summable_iff hn hm ξ (x k)).mpr (hnt k)]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  set t := (Tf n ξ i).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have h1 : ∀ k, -(D * (5 ^ n * t)) ≤ ∑' y : ξ.1, Gen.V m n (dist (x k) y.1) := by
    intro k
    refine le_trans ?_ (inter_ge hn hm hD1 (hnt k))
    have := ENNReal.toReal_mono hb (hnb k)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h5.le, ← ht] at this
    nlinarith
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := hE (intPt i) N x hxi hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h4 : c * (N : ℝ) ^ (1 + m / 2) - (C + D * 5 ^ n) * (N : ℝ) ^ 2 - (C + D * 5 ^ n) * t * N -
      μ * N ≤ Gen.energy m n x + ∑ k, ∑' y : ξ.1, Gen.V m n (dist (x k) y.1) - μ * N := by
    have h6 : 0 ≤ D * 5 ^ n * (N : ℝ) ^ 2 := by positivity
    have h7 : 0 ≤ C * t * N := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hβ]

/-- The excess `(n_i - K - ε T_i)₊`. -/
noncomputable def Zf (n ε K : ℝ) (S : Config) (i : ℤ × ℤ) : ℝ≥0∞ :=
  cnt S i - (ENNReal.ofReal K + ENNReal.ofReal ε * Tf n S i)

lemma measurable_Zf (n ε K : ℝ) (i : ℤ × ℤ) : Measurable fun S : Config => Zf n ε K S i :=
  (measurable_cnt i).sub (measurable_const.add ((measurable_Tf n i).const_mul _))

lemma Zf_le_cnt (n ε K : ℝ) (S : Config) (i : ℤ × ℤ) : Zf n ε K S i ≤ cnt S i := tsub_le_self

lemma measurable_expPow (θ p : ℝ) {f : Config → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun S => ENNReal.ofReal (Real.exp (θ * (f S).toReal ^ p)) :=
  ((hf.ennreal_toReal.pow_const p).const_mul θ).exp.ennreal_ofReal

lemma cnt_add (S : Config) {i : ℤ × ℤ} {N : ℕ} {x : Fin N → Plane} (hxi : Function.Injective x)
    (hx : ∀ k, x k ∈ cell i) : cnt ((S.out (cell i)).add x) i = N :=
  S.meas_add (measurableSet_cell i) hxi hx

/-- Exponential moments of the excesses. -/
theorem Zf_moment (hn : 2 < n) (hm : n < m) : ∃ θ : ℝ, 0 < θ ∧ ∀ ε M : ℝ, 0 < ε → 0 ≤ M →
    ∃ K : ℝ, 0 < K ∧ ∀ (β μ : ℝ) (P : Measure Config), 0 < β → |μ| ≤ M → IsLocal m n β μ P →
      ∀ i, ∫⁻ S, ENNReal.ofReal (Real.exp (θ * β * (Zf n ε K S i).toReal ^ (1 + m / 2))) ∂P ≤
        1 + ENNReal.ofReal (Real.exp 1) := by
  obtain ⟨c, D, hc, hD, hw⟩ := weight_le hn hm
  refine ⟨c / 2, by positivity, fun ε M hε hM => ?_⟩
  set B : ℝ := 2 / c * (D + D / ε + M) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < m / 2 - 1 by linarith)).eventually_ge_atTop B)
  refine ⟨max K₀ 1, by positivity, fun β μ P hβ hμ hP i => ?_⟩
  set K := max K₀ 1 with hK
  have := hP.prob
  rcases hP.cell i with h0 | hd
  · refine le_trans (le_of_eq ?_) le_self_add
    rw [← measure_univ (μ := P), ← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with S hS
    have h1 : Zf n ε K S i = 0 := le_zero_iff.mp (hS ▸ Zf_le_cnt n ε K S i)
    rw [h1, ENNReal.toReal_zero, Real.zero_rpow (by linarith), mul_zero, Real.exp_zero,
      ENNReal.ofReal_one]
  have hmain := dlr_bound hP.prob (z := intPt i) one_pos hd
    (measurable_expPow (c / 2 * β) (1 + m / 2) (measurable_Zf n ε K i)) ENNReal.one_ne_top
    ENNReal.one_ne_top (fun S N => ?_)
  · simpa using hmain
  filter_upwards [ae_injective N] with x hxi hx
  change ∀ k, x k ∈ cell i at hx
  change gWeight m n β μ (S.out (cell i)) x * ENNReal.ofReal (Real.exp (c / 2 * β *
    (Zf n ε K ((S.out (cell i)).add x) i).toReal ^ (1 + m / 2))) ≤ _
  set ξ := S.out (cell i) with hξ
  rw [one_mul]
  by_cases hZ : Zf n ε K (ξ.add x) i = 0
  · rw [hZ, ENNReal.toReal_zero, Real.zero_rpow (by linarith), mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one]
    exact le_self_add
  refine le_trans ?_ le_add_self
  -- the count is large
  have hcnt : cnt (ξ.add x) i = N := cnt_add S hxi hx
  have hTle : Tf n ξ i ≤ Tf n (ξ.add x) i := by
    have h := Tf_out_le n (ξ.add x) i i
    rwa [show (ξ.add x).out (cell i) = ξ from Config.out_add hx] at h
  have hlt : ENNReal.ofReal K + ENNReal.ofReal ε * Tf n ξ i < N := by
    have h : ENNReal.ofReal K + ENNReal.ofReal ε * Tf n (ξ.add x) i < N := by
      by_contra h
      exact hZ (by rw [Zf, hcnt]; exact tsub_eq_zero_of_le (not_lt.mp h))
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_right hTle _) _) h
  have hTt : Tf n ξ i ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne', add_top] at hlt
    exact not_top_lt hlt
  set t := (Tf n ξ i).toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hlt' : K + ε * t < N := by
    rw [← ENNReal.ofReal_toReal hTt, ← ht, ← ENNReal.ofReal_mul hε.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hlt
    exact hlt
  have hεt : 0 ≤ ε * t := by positivity
  have hNK : K ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hNK
  have hN0 : (0 : ℝ) < N := by linarith
  have hbig : B * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 + m / 2) := by
    have h1 := hK₀ N ((le_max_left _ _).trans hNK)
    have h2 : (N : ℝ) ^ (1 + m / 2) = (N : ℝ) ^ (m / 2 - 1) * (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0]
      congr 1; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hZN : (Zf n ε K (ξ.add x) i).toReal ≤ N := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (hcnt ▸ Zf_le_cnt n ε K (ξ.add x) i)
    simpa using this
  have hpow : (Zf n ε K (ξ.add x) i).toReal ^ (1 + m / 2) ≤ (N : ℝ) ^ (1 + m / 2) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hZN (by linarith)
  have hw1 := hw β μ hβ.le ξ i hTt N x hxi hx
  calc _ ≤ ENNReal.ofReal (Real.exp (-β * (c * (N : ℝ) ^ (1 + m / 2) - D * (N : ℝ) ^ 2 -
          D * t * N - μ * N))) *
        ENNReal.ofReal (Real.exp (c / 2 * β * (N : ℝ) ^ (1 + m / 2))) := by
        refine mul_le_mul' hw1 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
        have h1 : t ≤ N / ε := by rw [le_div_iff₀ hε]; nlinarith [le_max_right K₀ 1]
        have h2 : D * t * N ≤ D / ε * (N : ℝ) ^ 2 := by
          calc D * t * N ≤ D * (N / ε) * N := by gcongr
            _ = _ := by ring
        have h3 : μ * N ≤ M * (N : ℝ) ^ 2 := by
          have h4 : μ * N ≤ M * N := mul_le_mul_of_nonneg_right ((le_abs_self μ).trans hμ) hN0.le
          have h5 : M * (N : ℝ) ≤ M * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) hM
          linarith
        have h6 : c / 2 * (B * (N : ℝ) ^ 2) = (D + D / ε + M) * (N : ℝ) ^ 2 := by
          rw [hB]; field_simp
        have h7 := mul_le_mul_of_nonneg_left hbig (show 0 ≤ c / 2 by positivity)
        have h8 : 0 ≤ c / 2 * (N : ℝ) ^ (1 + m / 2) - D * (N : ℝ) ^ 2 - D * t * N - μ * N := by
          nlinarith
        nlinarith [mul_nonneg hβ.le h8]

/-! ### From the excesses to the counts -/

/-- The weighted counts are bounded by the weighted excesses. -/
lemma Tf_le_Zf (hn : 2 < n) {ε K : ℝ}
    (hε : ENNReal.ofReal ε * (ENNReal.ofReal (2 ^ n) * (2 * kap n)) ≤ 2⁻¹) {S : Config} {i : ℤ × ℤ}
    (hT : Tf n S i ≠ ⊤) :
    Tf n S i ≤ 2 * (∑' j, kw n (i - j) * Zf n ε K S j + ENNReal.ofReal K * kap n) := by
  set A := ∑' j, kw n (i - j) * Zf n ε K S j + ENNReal.ofReal K * kap n with hA
  have h1 : Tf n S i ≤ A + 2⁻¹ * Tf n S i := by
    calc Tf n S i ≤ ∑' j, (kw n (i - j) * Zf n ε K S j + (ENNReal.ofReal K * kw n (i - j) +
          ENNReal.ofReal ε * (kw n (i - j) * Tf n S j))) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          have h : cnt S j ≤ Zf n ε K S j + (ENNReal.ofReal K + ENNReal.ofReal ε * Tf n S j) :=
            le_tsub_add
          refine (mul_le_mul_right h _).trans (le_of_eq ?_)
          ring
      _ = A + ENNReal.ofReal ε * ∑' j, kw n (i - j) * Tf n S j := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            tsum_kw, ← add_assoc]
      _ ≤ A + ENNReal.ofReal ε * (ENNReal.ofReal (2 ^ n) * (2 * kap n) * Tf n S i) :=
          add_le_add_right (mul_le_mul_right (tsum_kw_Tf (by linarith) S i) _) _
      _ ≤ _ := by
          rw [← mul_assoc]
          exact add_le_add_right (mul_le_mul_left hε _) _
  have h2 : Tf n S i = 2⁻¹ * Tf n S i + 2⁻¹ * Tf n S i := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h3 : 2⁻¹ * Tf n S i ≤ A := by
    rw [h2, ← h2] at h1
    have h4 : 2⁻¹ * Tf n S i + 2⁻¹ * Tf n S i ≤ A + 2⁻¹ * Tf n S i := by rwa [← h2]
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp) hT)).mp h4
  calc Tf n S i = 2 * (2⁻¹ * Tf n S i) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right h3 _

lemma convexOn_expPow {a p : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) :
    ConvexOn ℝ (Ici 0) fun x : ℝ => Real.exp (a * x ^ p) := by
  have h1 : ConvexOn ℝ (Ici 0) fun x : ℝ => a * x ^ p := by
    simpa [smul_eq_mul] using (convexOn_rpow hp).smul ha
  refine ⟨h1.1, fun x hx y hy s t hs ht hst => ?_⟩
  exact (Real.exp_le_exp.mpr (h1.2 hx hy hs ht hst)).trans
    (convexOn_exp.2 (mem_univ _) (mem_univ _) hs ht hst)

/-- Jensen's inequality for `exp(a x^p)` and countable weights. -/
lemma jensen_expPow {ι : Type*} [Countable ι] {w z : ι → ℝ≥0∞} (hw : ∑' j, w j = 1)
    (hz : ∀ j, z j ≠ ⊤) (hwz : ∑' j, w j * z j ≠ ⊤) {a p : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) :
    ENNReal.ofReal (Real.exp (a * (∑' j, w j * z j).toReal ^ p)) ≤
      ∑' j, w j * ENNReal.ofReal (Real.exp (a * (z j).toReal ^ p)) := by
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  set ν : Measure ι := Measure.count.withDensity w with hν
  have hint : ∀ g : ι → ℝ≥0∞, ∫⁻ j, g j ∂ν = ∑' j, w j * g j := by
    intro g
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable w)
      (measurable_of_countable g), lintegral_count]
    rfl
  haveI : IsProbabilityMeasure ν := ⟨by
    have := hint fun _ => 1
    simpa [hw] using this⟩
  by_cases htop : ∑' j, w j * ENNReal.ofReal (Real.exp (a * (z j).toReal ^ p)) = ⊤
  · rw [htop]; exact le_top
  have hsm : ∀ f : ι → ℝ, AEStronglyMeasurable f ν := fun f =>
    (measurable_of_countable f).aestronglyMeasurable
  have hi1 : Integrable (fun j => (z j).toReal) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable (hsm _)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).mp ?_
    rw [hint]
    simpa only [ENNReal.ofReal_toReal (hz _)] using hwz
  have hi2 : Integrable (fun j => Real.exp (a * (z j).toReal ^ p)) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable (hsm _)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp ?_
    rwa [hint]
  have hJ := (convexOn_expPow ha hp).map_integral_le
    ((Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_rpow_const (by linarith)))).continuousOn) isClosed_Ici
    (Eventually.of_forall fun j => (ENNReal.toReal_nonneg : 0 ≤ (z j).toReal)) hi1 hi2
  have e1 : ∫ j, (z j).toReal ∂ν = (∑' j, w j * z j).toReal := by
    rw [integral_toReal (measurable_of_countable z).aemeasurable
      (Eventually.of_forall fun j => (hz j).lt_top), hint]
  rw [e1] at hJ
  refine (ENNReal.ofReal_le_ofReal hJ).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    hint]

lemma rpow_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp
  exact_mod_cast h

/-- Exponential moments of the weighted counts, uniformly in the law, in the cell, in the inverse
temperature, and in the chemical potential in a bounded set. -/
theorem exp_countsL (hn : 2 < n) (hm : n < m) {M : ℝ} (hM : 0 ≤ M) : ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
    ∀ (β μ : ℝ) (P : Measure Config), 0 < β → |μ| ≤ M → IsLocal m n β μ P → ∀ i,
      ∫⁻ S, ENNReal.ofReal (Real.exp (θ * β * (Tf n S i).toReal ^ (1 + m / 2))) ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * β)) := by
  obtain ⟨θ, hθ, hZ⟩ := Zf_moment hn hm
  have hκ := kap_ne_top hn
  set κ := (kap n).toReal with hκr
  have hκ1 : 1 ≤ κ := by
    have := ENNReal.toReal_mono hκ (one_le_kap n)
    simpa using this
  have hκe : kap n = ENNReal.ofReal κ := (ENNReal.ofReal_toReal hκ).symm
  set ε : ℝ := (2 * (2 ^ n * (2 * κ)))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε' : ENNReal.ofReal ε * (ENNReal.ofReal (2 ^ n) * (2 * kap n)) ≤ 2⁻¹ := by
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [hκe, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hε, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  obtain ⟨K, hK, hZ⟩ := hZ ε M hε0 hM
  set p : ℝ := 1 + m / 2 with hp
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  set L : ℝ := (2 * κ) ^ p * 2 ^ (p - 1) with hL
  have hL0 : 0 < L := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨θ / L, max (θ * K ^ p) (1 + Real.exp 1), by positivity, by positivity,
    fun β μ P hβ hμ hP i => ?_⟩
  have := hP.prob
  have hκ0 : kap n ≠ 0 := (lt_of_lt_of_le one_pos (one_le_kap n)).ne'
  set w : ℤ × ℤ → ℝ≥0∞ := fun j => (kap n)⁻¹ * kw n (i - j) with hw
  have hw1 : ∑' j, w j = 1 := by
    rw [hw, ENNReal.tsum_mul_left, tsum_kw, ENNReal.inv_mul_cancel hκ0 hκ]
  -- the pointwise bound
  have hpt : ∀ S : Config, Tf n S i ≠ ⊤ →
      ENNReal.ofReal (Real.exp (θ / L * β * (Tf n S i).toReal ^ p)) ≤
        ENNReal.ofReal (Real.exp (θ * β * K ^ p)) *
          ∑' j, w j * ENNReal.ofReal (Real.exp (θ * β * (Zf n ε K S j).toReal ^ p)) := by
    intro S hT
    set A := ∑' j, w j * Zf n ε K S j with hA
    have e1 : kap n * A = ∑' j, kw n (i - j) * Zf n ε K S j := by
      rw [hA, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [hw, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hκ0 hκ, one_mul]
    have hAt : A ≠ ⊤ := by
      have h1 : kap n * A ≤ Tf n S i := by
        rw [e1]
        exact ENNReal.tsum_le_tsum fun j => mul_le_mul_right (Zf_le_cnt n ε K S j) _
      intro h
      rw [h, ENNReal.mul_top hκ0] at h1
      exact hT (top_le_iff.mp h1)
    have h1 : Tf n S i ≤ ENNReal.ofReal (2 * κ * (A.toReal + K)) := by
      refine (Tf_le_Zf hn (K := K) hε' hT).trans (le_of_eq ?_)
      rw [← e1, mul_comm (ENNReal.ofReal K), ← mul_add, mul_assoc,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add ENNReal.toReal_nonneg hK.le, ENNReal.ofReal_toReal hAt, ← hκe]
      simp
    have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
    have h2 : (Tf n S i).toReal ≤ 2 * κ * (A.toReal + K) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have h3 : (Tf n S i).toReal ^ p ≤ L * (A.toReal ^ p + K ^ p) := by
      calc (Tf n S i).toReal ^ p ≤ (2 * κ * (A.toReal + K)) ^ p :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg h2 (by linarith)
        _ = (2 * κ) ^ p * (A.toReal + K) ^ p := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (2 * κ) ^ p * (2 ^ (p - 1) * (A.toReal ^ p + K ^ p)) :=
            mul_le_mul_of_nonneg_left (rpow_add_le hA0 hK.le hp1) (by positivity)
        _ = _ := by rw [hL]; ring
    have h4 : θ / L * β * (Tf n S i).toReal ^ p ≤ θ * β * K ^ p + θ * β * A.toReal ^ p := by
      calc θ / L * β * (Tf n S i).toReal ^ p ≤ θ / L * β * (L * (A.toReal ^ p + K ^ p)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp; ring
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h4)).trans ?_
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right (jensen_expPow hw1 (fun j => ?_) hAt (by positivity) hp1) _
    exact ne_top_of_le_ne_top (cnt_ne_top S j) (Zf_le_cnt n ε K S j)
  calc _ ≤ ∫⁻ S, ENNReal.ofReal (Real.exp (θ * β * K ^ p)) *
          ∑' j, w j * ENNReal.ofReal (Real.exp (θ * β * (Zf n ε K S j).toReal ^ p)) ∂P :=
        lintegral_mono_ae ((hP.tf i).mono hpt)
    _ = ENNReal.ofReal (Real.exp (θ * β * K ^ p)) * ∑' j, w j *
          ∫⁻ S, ENNReal.ofReal (Real.exp (θ * β * (Zf n ε K S j).toReal ^ p)) ∂P := by
        have hmz : ∀ j, Measurable fun S : Config =>
            ENNReal.ofReal (Real.exp (θ * β * (Zf n ε K S j).toReal ^ p)) := fun j =>
          measurable_expPow (θ * β) p (measurable_Zf n ε K j)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum fun j => ((hmz j).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun j => lintegral_const_mul _ (hmz j)
    _ ≤ ENNReal.ofReal (Real.exp (θ * β * K ^ p)) * ∑' j, w j * (1 + ENNReal.ofReal (Real.exp 1)) :=
        mul_le_mul_right (ENNReal.tsum_le_tsum fun j =>
          mul_le_mul_right (hZ β μ P hβ hμ hP j) _) _
    _ = ENNReal.ofReal ((1 + Real.exp 1) * Real.exp (θ * K ^ p * β)) := by
        rw [ENNReal.tsum_mul_right, hw1, one_mul, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one he.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          mul_comm (Real.exp _)]
        congr 3; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (by positivity))
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hβ.le

/-- Exponential moments of the weighted counts in Gibbs states. -/
theorem exp_counts (hn : 2 < n) (hm : n < m) {M : ℝ} (hM : 0 ≤ M) : ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
    ∀ (β μ : ℝ) (P : Measure Config), 0 < β → |μ| ≤ M → IsGibbs m n β μ P → ∀ i,
      ∫⁻ S, ENNReal.ofReal (Real.exp (θ * β * (Tf n S i).toReal ^ (1 + m / 2))) ∂P ≤
        ENNReal.ofReal (C * Real.exp (C * β)) := by
  obtain ⟨θ, C, hθ, hC, h⟩ := exp_countsL hn hm hM
  exact ⟨θ, C, hθ, hC, fun β μ P hβ hμ hP i => h β μ P hβ hμ (hP.isLocal hn hm) i⟩

end LJ.Exp
