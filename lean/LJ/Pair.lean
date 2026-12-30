import LJ.Lattice
import LJ.Poisson
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Radial Fourier pairs of profiles and their lattice identities

A `RadialPair` consists of profiles `f`, `g` in the variable `s = b|x|²` with
`𝓕 (x ↦ f(b|x|²)) = (ξ ↦ g(b|ξ|²))`, together with derivative and decay information.
This file derives everything that the energy theorems need from such a pair:

* positive definiteness (finite point sets),
* Poisson summation on periodic configurations,
* the two identities obtained from the dilated triangular lattice (value and derivative).
-/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat hexPoint)

structure RadialPair where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  g : ℝ → ℝ
  g' : ℝ → ℝ
  deriv_f : ∀ s, HasDerivAt f (f' s) s
  deriv_g : ∀ y, 0 < y → HasDerivAt g (g' y) y
  C : ℝ
  bound_f : ∀ s, 0 ≤ s → |f s| ≤ C / (1 + s) ^ 3
  bound_f' : ∀ s, 0 ≤ s → |f' s| ≤ C / (1 + s) ^ 4
  bound_g : ∀ y, 0 ≤ y → |g y| ≤ C / (1 + y) ^ 3
  bound_g' : ∀ y, 0 < y → |g' y| ≤ C / (1 + y) ^ 4
  fourier : ∀ ξ : Plane,
    𝓕 (fun x : Plane => (f (b * ‖x‖ ^ 2) : ℂ)) ξ = (g (b * ‖ξ‖ ^ 2) : ℂ)

namespace RadialPair

variable (P : RadialPair)

lemma C_nonneg : 0 ≤ P.C := by
  have h := (abs_nonneg _).trans (P.bound_f 0 le_rfl)
  simpa using h

/-- The physical-space function. -/
noncomputable def fx (x : Plane) : ℂ := (P.f (b * ‖x‖ ^ 2) : ℂ)

lemma continuous_f : Continuous P.f :=
  continuous_iff_continuousAt.mpr fun s => (P.deriv_f s).continuousAt

lemma continuous_fx : Continuous P.fx :=
  Complex.continuous_ofReal.comp (P.continuous_f.comp (by fun_prop))

lemma b_le_one : b ≤ 1 := by nlinarith [b_sq, b_pos]

lemma quad_of_bound {h : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s, 0 ≤ s → |h s| ≤ C / (1 + s) ^ 3) :
    QuadDecay (fun x : Plane => (h (b * ‖x‖ ^ 2) : ℂ)) := by
  refine ⟨C / b ^ 3, fun x => ?_⟩
  have hb0 := b_pos
  have hb1 := b_le_one
  have hr : 0 ≤ b * ‖x‖ ^ 2 := mul_nonneg hb0.le (sq_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (hb _ hr).trans ?_
  have h1 : b * (1 + ‖x‖ ^ 2) ≤ 1 + b * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x‖]
  have h2 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  have h3 : b ^ 3 * (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + b * ‖x‖ ^ 2) ^ 3 := by
    calc b ^ 3 * (1 + ‖x‖ ^ 2) ^ 2 ≤ b ^ 3 * (1 + ‖x‖ ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (by norm_num)) (by positivity)
      _ = (b * (1 + ‖x‖ ^ 2)) ^ 3 := by rw [mul_pow]
      _ ≤ (1 + b * ‖x‖ ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  rw [div_div]
  exact div_le_div_of_nonneg_left hC (by positivity) h3

lemma quadDecay_fx : QuadDecay P.fx := quad_of_bound P.C_nonneg P.bound_f

lemma fourier_fx : 𝓕 P.fx = fun ξ => (P.g (b * ‖ξ‖ ^ 2) : ℂ) := funext P.fourier

lemma quadDecay_fourier_fx : QuadDecay (𝓕 P.fx) := by
  rw [P.fourier_fx]
  exact quad_of_bound P.C_nonneg P.bound_g

lemma integrable_of_quadDecay {φ : Plane → ℂ} (hc : AEStronglyMeasurable φ) (h : QuadDecay φ) :
    Integrable φ := by
  obtain ⟨C, hC⟩ := h
  have hi : Integrable (fun x : Plane => C * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) := by
    refine (integrable_rpow_neg_one_add_norm_sq (E := Plane) (r := 4) ?_).const_mul C
    rw [finrank_euclideanSpace_fin]; norm_num
  refine hi.mono' hc (Filter.Eventually.of_forall fun x => ?_)
  have h1 : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
  have h2 : (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_neg h1, Real.rpow_natCast, ← div_eq_mul_inv]
  exact hC x

lemma integrable_fx : Integrable P.fx :=
  integrable_of_quadDecay P.continuous_fx.aestronglyMeasurable P.quadDecay_fx

lemma integrable_fourier_fx : Integrable (𝓕 P.fx) := by
  refine integrable_of_quadDecay ?_ P.quadDecay_fourier_fx
  have h : Continuous (𝓕 P.fx) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) P.integrable_fx
  exact h.aestronglyMeasurable

lemma continuous_fourier_fx : Continuous (𝓕 P.fx) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) P.integrable_fx

/-! ### Positive definiteness -/

/-- The structure factor. -/
noncomputable def sfac {ι : Type*} [Fintype ι] (u : ι → Plane) (ξ : Plane) : ℂ :=
  ∑ j, Complex.exp (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ))

lemma continuous_sfac {ι : Type*} [Fintype ι] (u : ι → Plane) : Continuous (sfac u) := by
  unfold sfac; fun_prop

lemma sum_exp_sub {ι : Type*} [Fintype ι] (u : ι → Plane) (ξ : Plane) :
    ∑ i, ∑ j, Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) =
      (Complex.normSq (sfac u ξ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, sfac, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [inner_sub_left]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma inversion (x : Plane) :
    P.fx x = ∫ ξ : Plane,
      Complex.exp (2 * π * Complex.I * (inner ℝ x ξ : ℝ)) * (P.g (b * ‖ξ‖ ^ 2) : ℂ) := by
  have h := congrFun (P.continuous_fx.fourierInv_fourier_eq P.integrable_fx
    P.integrable_fourier_fx) x
  rw [← h, Real.fourierInv_eq', P.fourier_fx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_comm]
  push_cast
  ring

lemma sum_pairs_eq_integral {N : ℕ} (u : Fin N → Plane) :
    ∑ i, ∑ j, P.f (b * ‖u j - u i‖ ^ 2) =
      ∫ ξ : Plane, P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (sfac u ξ) := by
  have hi : ∀ x : Plane, Integrable (fun ξ : Plane =>
      Complex.exp (2 * π * Complex.I * (inner ℝ x ξ : ℝ)) * (P.g (b * ‖ξ‖ ^ 2) : ℂ)) := by
    intro x
    have h := P.integrable_fourier_fx
    rw [P.fourier_fx] at h
    refine h.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (by fun_prop : Continuous fun ξ : Plane =>
        Complex.exp (2 * π * Complex.I * (inner ℝ x ξ : ℝ))).aestronglyMeasurable
    · have h0 : (2 * π * Complex.I * (inner ℝ x ξ : ℝ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [Complex.norm_exp, h0, Real.exp_zero]
  have key : ((∑ i, ∑ j, P.f (b * ‖u j - u i‖ ^ 2) : ℝ) : ℂ) =
      ((∫ ξ : Plane, P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (sfac u ξ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    have h1 : ∀ i j : Fin N, (P.f (b * ‖u j - u i‖ ^ 2) : ℂ) = ∫ ξ : Plane,
        Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) *
          (P.g (b * ‖ξ‖ ^ 2) : ℂ) := fun i j => P.inversion (u j - u i)
    simp_rw [h1]
    have h2 : ∀ i : Fin N, ∑ j : Fin N, ∫ ξ : Plane,
          Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) * (P.g (b * ‖ξ‖ ^ 2) : ℂ) =
        ∫ ξ : Plane, ∑ j : Fin N,
          Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) ξ : ℝ)) * (P.g (b * ‖ξ‖ ^ 2) : ℂ) :=
      fun i => (integral_finsetSum Finset.univ (fun j _ => hi _)).symm
    simp_rw [h2]
    rw [← integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [← Finset.sum_mul]
    rw [sum_exp_sub, mul_comm]
  exact_mod_cast key

lemma integrable_g_normSq {N : ℕ} (u : Fin N → Plane) :
    Integrable (fun ξ : Plane => P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (sfac u ξ)) := by
  have h := P.integrable_fourier_fx.norm
  rw [P.fourier_fx] at h
  have h' : Integrable (fun ξ : Plane => P.g (b * ‖ξ‖ ^ 2)) := by
    refine h.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · have hc := Complex.continuous_re.comp P.continuous_fourier_fx
      rw [P.fourier_fx] at hc
      exact hc.aestronglyMeasurable
    · simp
  refine h'.mul_bdd (c := (N : ℝ) ^ 2)
    ((Complex.continuous_normSq.comp (continuous_sfac u)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  have : ∀ j : Fin N, ‖Complex.exp (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ))‖ = 1 := by
    intro j
    have h0 : (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [Complex.norm_exp, h0, Real.exp_zero]
  simp [this]

/-- Strict positivity of the quadratic form when `g > 0` near `0`. -/
lemma sum_pairs_pos (hg : ∀ y, 0 ≤ y → 0 ≤ P.g y) (hpos : ∀ y, 0 < y → y < 1 → 0 < P.g y)
    {N : ℕ} (hN : 0 < N) (u : Fin N → Plane) :
    0 < ∑ i, ∑ j, P.f (b * ‖u j - u i‖ ^ 2) := by
  rw [P.sum_pairs_eq_integral u]
  have hnn : ∀ ξ : Plane, 0 ≤ P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (sfac u ξ) := fun ξ =>
    mul_nonneg (hg _ (mul_nonneg b_pos.le (sq_nonneg _))) (Complex.normSq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg hnn (P.integrable_g_normSq u)]
  -- a small punctured ball around the origin lies in the support
  have h0 : sfac u 0 ≠ 0 := by
    have : sfac u 0 = (N : ℂ) := by simp [sfac]
    rw [this]
    exact_mod_cast hN.ne'
  have hev : ∀ᶠ ξ in nhds (0 : Plane), sfac u ξ ≠ 0 ∧ b * ‖ξ‖ ^ 2 < 1 := by
    refine ((continuous_sfac u).continuousAt.eventually_ne h0).and ?_
    have hc : Continuous fun ξ : Plane => b * ‖ξ‖ ^ 2 := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set e : Plane := EuclideanSpace.single (0 : Fin 2) (r / 2) with he
  have hne : ‖e‖ = r / 2 := by
    rw [he, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  have hsub : Metric.ball e (r / 2) ⊆
      Function.support (fun ξ : Plane => P.g (b * ‖ξ‖ ^ 2) * Complex.normSq (sfac u ξ)) := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    have h1 : ‖ξ‖ < r := by
      have := norm_le_norm_add_norm_sub' ξ e
      rw [hne] at this
      linarith
    have h2 : ξ ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, hne] at hξ
      exact lt_irrefl _ hξ
    have h3 := hball ξ (by rwa [Metric.mem_ball, dist_zero_right])
    have h4 : 0 < b * ‖ξ‖ ^ 2 := mul_pos b_pos (pow_pos (norm_pos_iff.mpr h2) 2)
    rw [Function.mem_support]
    exact (mul_pos (hpos _ h4 h3.2) (Complex.normSq_pos.mpr h3.1)).ne'
  exact (Metric.measure_ball_pos volume e (by linarith)).trans_le (measure_mono hsub)

/-! ### Periodic configurations -/

/-- Poisson summation for a periodic configuration with points `u` and period basis `B`. -/
lemma periodic_poisson (B : Module.Basis (Fin 2) ℝ Plane) {ι : Type*} [Fintype ι] (u : ι → Plane) :
    (∀ i j, Summable (fun n : Fin 2 → ℤ => P.f (b * ‖u j - u i + lvec B n‖ ^ 2))) ∧
    Summable (fun k : Fin 2 → ℤ =>
      P.g (b * ‖dvec B k‖ ^ 2) * Complex.normSq (sfac u (dvec B k))) ∧
    ∑ i, ∑ j, ∑' n : Fin 2 → ℤ, P.f (b * ‖u j - u i + lvec B n‖ ^ 2) =
      (covol B)⁻¹ * ∑' k : Fin 2 → ℤ,
        P.g (b * ‖dvec B k‖ ^ 2) * Complex.normSq (sfac u (dvec B k)) := by
  have hp := fun x : Plane => poisson_lattice B P.fx P.continuous_fx P.quadDecay_fx
    P.quadDecay_fourier_fx x
  have hsum : ∀ i j, Summable (fun n : Fin 2 → ℤ => P.f (b * ‖u j - u i + lvec B n‖ ^ 2)) :=
    fun i j => Complex.summable_ofReal.mp (hp (u j - u i)).1
  have hgsum : Summable (fun k : Fin 2 → ℤ => P.g (b * ‖dvec B k‖ ^ 2)) := by
    have h := summable_dvec B P.quadDecay_fourier_fx
    rw [P.fourier_fx] at h
    exact Complex.summable_ofReal.mp h
  have hbd : ∀ ξ, Complex.normSq (sfac u ξ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    intro ξ
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    have : ∀ j : ι, ‖Complex.exp (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ))‖ = 1 := by
      intro j
      have h0 : (2 * π * Complex.I * (inner ℝ (u j) ξ : ℝ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [Complex.norm_exp, h0, Real.exp_zero]
    simp [this]
  have hS : Summable (fun k : Fin 2 → ℤ =>
      P.g (b * ‖dvec B k‖ ^ 2) * Complex.normSq (sfac u (dvec B k))) := by
    refine Summable.of_norm_bounded (hgsum.norm.mul_right ((Fintype.card ι : ℝ) ^ 2))
      (fun k => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hbd _) (norm_nonneg _)
  refine ⟨hsum, hS, ?_⟩
  have key : ((∑ i, ∑ j, ∑' n : Fin 2 → ℤ, P.f (b * ‖u j - u i + lvec B n‖ ^ 2) : ℝ) : ℂ) =
      (((covol B)⁻¹ * ∑' k : Fin 2 → ℤ,
        P.g (b * ‖dvec B k‖ ^ 2) * Complex.normSq (sfac u (dvec B k)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_tsum]
    simp only [Complex.ofReal_sum, Complex.ofReal_tsum, Complex.ofReal_mul]
    have h1 : ∀ i j, ∑' n : Fin 2 → ℤ, (P.f (b * ‖u j - u i + lvec B n‖ ^ 2) : ℂ) =
        ((covol B)⁻¹ : ℝ) * ∑' k : Fin 2 → ℤ,
          Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) (dvec B k) : ℝ)) *
            (P.g (b * ‖dvec B k‖ ^ 2) : ℂ) := by
      intro i j
      have h := (hp (u j - u i)).2.2
      simp only [P.fourier_fx] at h
      exact h
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    have h2 : ∀ i j, Summable (fun k : Fin 2 → ℤ =>
        Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) (dvec B k) : ℝ)) *
          (P.g (b * ‖dvec B k‖ ^ 2) : ℂ)) := by
      intro i j
      have h := (hp (u j - u i)).2.1
      simp only [P.fourier_fx] at h
      exact h
    have h3 : ∀ i, ∑ j, ∑' k : Fin 2 → ℤ,
          Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) (dvec B k) : ℝ)) *
            (P.g (b * ‖dvec B k‖ ^ 2) : ℂ) =
        ∑' k : Fin 2 → ℤ, ∑ j,
          Complex.exp (2 * π * Complex.I * (inner ℝ (u j - u i) (dvec B k) : ℝ)) *
            (P.g (b * ‖dvec B k‖ ^ 2) : ℂ) :=
      fun i => (Summable.tsum_finsetSum (fun j _ => h2 i j)).symm
    simp_rw [h3]
    rw [← Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => h2 i j))]
    refine tsum_congr (fun k => ?_)
    simp only [← Finset.sum_mul]
    rw [sum_exp_sub, mul_comm]
  exact_mod_cast key

/-! ### The dilated triangular lattice -/

lemma hexPoint_coord_sq (p : ℤ × ℤ) : b * ‖hexPoint p‖ ^ 2 = hexNat p :=
  OAI.SharpPlanar.hexPoint_radius p

end RadialPair

/-! ### A basis of the coarea-one triangular lattice -/

open OAI.SharpPlanar (hexPoint_radius)

lemma sqrt_b_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr b_pos

/-- The two generators. -/
noncomputable def agen : Fin 2 → Plane := ![hexPoint (1, 0), hexPoint (0, 1)]

lemma sum_agen (c : Fin 2 → ℝ) :
    ∑ j, c j • agen j =
      !₂[(c 0 + c 1 / 2) / Real.sqrt b, Real.sqrt b * c 1] := by
  ext i
  fin_cases i <;> simp [agen, hexPoint, Fin.sum_univ_two] <;> ring

lemma agen_li : LinearIndependent ℝ agen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [sum_agen] at hc
  have h0 := congrArg (fun v : Plane => v 0) hc
  have h1 := congrArg (fun v : Plane => v 1) hc
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
  have hs := sqrt_b_pos.ne'
  have c1 : c 1 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hs
    · exact h
  have c0 : c 0 = 0 := by
    rw [c1, zero_div, add_zero, div_eq_zero_iff] at h0
    exact h0.resolve_right hs
  intro i
  fin_cases i
  · exact c0
  · exact c1

noncomputable def abasis : Module.Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank agen_li (by simp)

@[simp] lemma coe_abasis : ⇑abasis = agen := coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- The basis of the dilated lattice `t · A`. -/
noncomputable def tbasis (t : ℝ) (ht : t ≠ 0) : Module.Basis (Fin 2) ℝ Plane :=
  abasis.unitsSMul (fun _ => Units.mk0 t ht)

lemma tbasis_apply (t : ℝ) (ht : t ≠ 0) (j : Fin 2) : tbasis t ht j = t • agen j := by
  simp [tbasis, Module.Basis.unitsSMul_apply, Units.smul_def]

lemma lvec_tbasis (t : ℝ) (ht : t ≠ 0) (n : Fin 2 → ℤ) :
    lvec (tbasis t ht) n = t • hexPoint (n 0, n 1) := by
  unfold lvec
  simp_rw [tbasis_apply, smul_comm _ t]
  rw [← Finset.smul_sum]
  congr 1
  rw [sum_agen]
  ext i
  fin_cases i <;> simp [hexPoint]

lemma covol_tbasis (t : ℝ) (ht : t ≠ 0) : covol (tbasis t ht) = t ^ 2 := by
  have h : bmat (tbasis t ht) =
      !![t / Real.sqrt b, t / (2 * Real.sqrt b); 0, t * Real.sqrt b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bmat, tbasis_apply, agen, hexPoint] <;> ring
  unfold covol
  rw [h, Matrix.det_fin_two_of]
  have hs := sqrt_b_pos.ne'
  have : t / Real.sqrt b * (t * Real.sqrt b) - t / (2 * Real.sqrt b) * 0 = t ^ 2 := by
    field_simp
    ring
  rw [this, abs_of_nonneg (sq_nonneg t)]

/-- `ℤ²` indexing of the dual lattice: `k ↦ (k₀, -k₁)`. -/
def dualIndex : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
  (finTwoArrowEquiv ℤ).trans ((Equiv.refl ℤ).prodCongr (Equiv.neg ℤ))

lemma norm_dvec_tbasis (t : ℝ) (ht : t ≠ 0) (k : Fin 2 → ℤ) :
    b * ‖dvec (tbasis t ht) k‖ ^ 2 = (hexNat (dualIndex k) : ℝ) / t ^ 2 := by
  have hs := sqrt_b_pos.ne'
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt b_pos.le
  set w : Plane := !₂[Real.sqrt b * (k 0 : ℝ) / t,
    ((k 1 : ℝ) - (k 0 : ℝ) / 2) / (Real.sqrt b * t)] with hw
  have hin : ∀ u : Fin 2 → ℝ,
      inner ℝ (WithLp.toLp 2 (Matrix.mulVec (bmat (tbasis t ht)) u)) w = ∑ i, (k i : ℝ) * u i := by
    intro u
    rw [toLp_mulVec_bmat]
    simp_rw [tbasis_apply, smul_smul]
    rw [sum_agen, hw]
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    field_simp
    ring
  have heq : dvec (tbasis t ht) k = w := by
    refine ext_inner_left ℝ (fun z => ?_)
    have hz : z = WithLp.toLp 2 (Matrix.mulVec (bmat (tbasis t ht))
        (Matrix.mulVec (bmat (tbasis t ht))⁻¹ z.ofLp)) := by
      rw [Matrix.mulVec_mulVec, bmat_mul_inv, Matrix.one_mulVec]
    rw [hz, inner_dvec, hin]
  rw [heq, hw, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  have hn : (hexNat (dualIndex k) : ℝ) =
      (k 0 : ℝ) ^ 2 - (k 0 : ℝ) * (k 1 : ℝ) + (k 1 : ℝ) ^ 2 := by
    rw [hexNat_cast]
    simp [dualIndex, finTwoArrowEquiv]
    ring
  rw [hn, div_pow, div_pow, mul_pow, mul_pow, hsq]
  have hb := b_pos.ne'
  field_simp
  linear_combination (4 * (k 0 : ℝ) ^ 2) * b_sq

namespace RadialPair

variable (P : RadialPair)

/-- Poisson summation on the dilated triangular lattice. -/
lemma hex_poisson {σ : ℝ} (hσ : 0 < σ) :
    ∑' p : ℤ × ℤ, P.f (σ * hexNat p) = σ⁻¹ * ∑' p : ℤ × ℤ, P.g (hexNat p / σ) := by
  set t := Real.sqrt σ with ht
  have ht0 : t ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have ht2 : t ^ 2 = σ := Real.sq_sqrt hσ.le
  have h := (P.periodic_poisson (tbasis t ht0) (fun _ : Fin 1 => (0 : Plane))).2.2
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_self,
    zero_add] at h
  have h1 : ∀ n : Fin 2 → ℤ, b * ‖lvec (tbasis t ht0) n‖ ^ 2 =
      σ * hexNat (finTwoArrowEquiv ℤ n) := by
    intro n
    rw [lvec_tbasis, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht2]
    have : finTwoArrowEquiv ℤ n = (n 0, n 1) := by simp [finTwoArrowEquiv]
    rw [this, ← hexPoint_radius]
    ring
  have h2 : ∀ k : Fin 2 → ℤ, Complex.normSq
      (sfac (fun _ : Fin 1 => (0 : Plane)) (dvec (tbasis t ht0) k)) = 1 := by
    intro k; simp [sfac]
  simp only [h1, h2, mul_one, norm_dvec_tbasis, ht2, covol_tbasis] at h
  rw [(finTwoArrowEquiv ℤ).tsum_eq (fun p => P.f (σ * hexNat p))] at h
  rw [dualIndex.tsum_eq (fun p => P.g (hexNat p / σ))] at h
  exact h

lemma majorant_bound (m : ℕ) {c C : ℝ} (hC : 0 ≤ C) (hc : (m : ℝ) / 2 ≤ c) :
    (m : ℝ) * (C / (1 + c) ^ 4) ≤ 16 * C / (1 + (m : ℝ)) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (1 + (m : ℝ)) / 2 ≤ 1 + c := by linarith
  have h2 : ((1 + (m : ℝ)) / 2) ^ 4 ≤ (1 + c) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h3 : C / (1 + c) ^ 4 ≤ C / ((1 + (m : ℝ)) / 2) ^ 4 :=
    div_le_div_of_nonneg_left hC (by positivity) h2
  refine (mul_le_mul_of_nonneg_left h3 hm).trans ?_
  have h4 : (m : ℝ) * (C / ((1 + (m : ℝ)) / 2) ^ 4) = 16 * C * ((m : ℝ) / (1 + m) ^ 4) := by
    rw [div_pow]; field_simp; ring
  rw [h4, div_eq_mul_inv (16 * C)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc (m : ℝ) * (1 + m) ^ 2 ≤ (1 + m) * (1 + m) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (1 + m) ^ 4 := by
        have h5 : (1 : ℝ) ≤ 1 + m := by linarith
        calc (1 + (m : ℝ)) * (1 + m) ^ 2 = (1 + (m : ℝ)) ^ 3 := by ring
          _ ≤ (1 + (m : ℝ)) ^ 4 := pow_le_pow_right₀ h5 (by norm_num)

lemma summable_f_hex : Summable (fun p : ℤ × ℤ => P.f (hexNat p)) := by
  refine summable_hex_of_bound P.C (fun p => ?_)
  have hm : (0 : ℝ) ≤ hexNat p := Nat.cast_nonneg _
  exact (P.bound_f _ hm).trans (div_le_div_of_nonneg_left P.C_nonneg (by positivity)
    (pow_le_pow_right₀ (by linarith) (by norm_num)))

lemma summable_g_hex : Summable (fun p : ℤ × ℤ => P.g (hexNat p)) := by
  refine summable_hex_of_bound P.C (fun p => ?_)
  have hm : (0 : ℝ) ≤ hexNat p := Nat.cast_nonneg _
  exact (P.bound_g _ hm).trans (div_le_div_of_nonneg_left P.C_nonneg (by positivity)
    (pow_le_pow_right₀ (by linarith) (by norm_num)))

/-- Value identity at `σ = 1`. -/
lemma poisson_value : ∑' p : ℤ × ℤ, P.f (hexNat p) = ∑' p : ℤ × ℤ, P.g (hexNat p) := by
  have h := P.hex_poisson one_pos
  simpa using h

lemma summable_mf' : Summable (fun p : ℤ × ℤ => (hexNat p : ℝ) * P.f' (hexNat p)) := by
  refine summable_hex_of_bound (16 * P.C) (fun p => ?_)
  have hm : (0 : ℝ) ≤ hexNat p := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hm]
  exact (mul_le_mul_of_nonneg_left (P.bound_f' _ hm) hm).trans
    (majorant_bound (hexNat p) P.C_nonneg (by linarith))

lemma summable_mg' : Summable (fun p : ℤ × ℤ => (hexNat p : ℝ) * P.g' (hexNat p)) := by
  refine summable_hex_of_bound (16 * P.C) (fun p => ?_)
  have hm : (0 : ℝ) ≤ hexNat p := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hm]
  rcases Nat.eq_zero_or_pos (hexNat p) with h | h
  · rw [h]; simp [P.C_nonneg]
  · have hm0 : (0 : ℝ) < hexNat p := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left (P.bound_g' _ hm0) hm).trans
      (majorant_bound (hexNat p) P.C_nonneg (by linarith))

/-- Derivative identity at `σ = 1`. -/
lemma poisson_deriv : ∑' p : ℤ × ℤ, (hexNat p : ℝ) * P.f' (hexNat p) =
    -(∑' p : ℤ × ℤ, P.g (hexNat p)) - ∑' p : ℤ × ℤ, (hexNat p : ℝ) * P.g' (hexNat p) := by
  have hC := P.C_nonneg
  set I : Set ℝ := Ioo (1 / 2) 2 with hI
  have hIo : IsOpen I := isOpen_Ioo
  have hIc : IsPreconnected I := (convex_Ioo _ _).isPreconnected
  have h1I : (1 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hmaj : ∀ C' : ℝ, Summable (fun p : ℤ × ℤ => C' / (1 + (hexNat p : ℝ)) ^ 2) := by
    intro C'
    simpa only [div_eq_mul_inv] using summable_hex_majorant.mul_left C'
  -- left side
  have hL : HasDerivAt (fun σ : ℝ => ∑' p : ℤ × ℤ, P.f (σ * hexNat p))
      (∑' p : ℤ × ℤ, (hexNat p : ℝ) * P.f' (hexNat p)) 1 := by
    have h := hasDerivAt_tsum_of_isPreconnected
      (g := fun (p : ℤ × ℤ) (σ : ℝ) => P.f (σ * hexNat p))
      (g' := fun (p : ℤ × ℤ) (σ : ℝ) => (hexNat p : ℝ) * P.f' (σ * hexNat p))
      (hmaj (16 * P.C)) hIo hIc
      (fun p σ _ => by
        have h := (P.deriv_f (σ * hexNat p)).comp σ ((hasDerivAt_id σ).mul_const (hexNat p : ℝ))
        exact h.congr_deriv (by ring))
      (fun p σ hσ => by
        have hm : (0 : ℝ) ≤ hexNat p := Nat.cast_nonneg _
        have hσ0 : (0 : ℝ) ≤ σ := by linarith [hσ.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
        refine (mul_le_mul_of_nonneg_left (P.bound_f' _ (mul_nonneg hσ0 hm)) hm).trans
          (majorant_bound (hexNat p) hC ?_)
        nlinarith [hσ.1])
      h1I (by simpa using P.summable_f_hex) h1I
    simpa using h
  -- right side
  set G' : ℤ × ℤ → ℝ → ℝ := fun p σ =>
    if hexNat p = 0 then 0 else P.g' (hexNat p / σ) * (-(hexNat p : ℝ) / σ ^ 2) with hG'
  have hR0 : HasDerivAt (fun σ : ℝ => ∑' p : ℤ × ℤ, P.g (hexNat p / σ))
      (∑' p : ℤ × ℤ, G' p 1) 1 := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (p : ℤ × ℤ) (σ : ℝ) => P.g (hexNat p / σ)) (g' := G')
      (hmaj (4 * (16 * P.C))) hIo hIc (fun p σ hσ => ?_) (fun p σ hσ => ?_) h1I
      (by simpa using P.summable_g_hex) h1I
    · have hσ0 : (0 : ℝ) < σ := by linarith [hσ.1]
      rcases Nat.eq_zero_or_pos (hexNat p) with h | h
      · simp only [hG', h, if_pos, Nat.cast_zero, zero_div]
        exact hasDerivAt_const σ (P.g 0)
      · have hm0 : (0 : ℝ) < hexNat p := by exact_mod_cast h
        have hd : HasDerivAt (fun σ : ℝ => (hexNat p : ℝ) / σ) (-(hexNat p : ℝ) / σ ^ 2) σ := by
          have := (hasDerivAt_inv hσ0.ne').const_mul (hexNat p : ℝ)
          simpa only [div_eq_mul_inv, neg_mul, mul_neg] using this
        have := (P.deriv_g _ (div_pos hm0 hσ0)).comp σ hd
        simp only [hG', if_neg h.ne']
        exact this
    · have hσ0 : (0 : ℝ) < σ := by linarith [hσ.1]
      rcases Nat.eq_zero_or_pos (hexNat p) with h | h
      · simp only [hG', h, if_pos, norm_zero, Nat.cast_zero, add_zero, one_pow, div_one]
        positivity
      · have hm0 : (0 : ℝ) < hexNat p := by exact_mod_cast h
        have hm : (0 : ℝ) ≤ hexNat p := hm0.le
        simp only [hG', if_neg h.ne']
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_nonneg hm,
          abs_of_nonneg (sq_nonneg σ)]
        have hc : (hexNat p : ℝ) / 2 ≤ hexNat p / σ :=
          div_le_div_of_nonneg_left hm hσ0 (by linarith [hσ.2])
        have h1 := majorant_bound (hexNat p) hC hc
        have h2 := P.bound_g' _ (div_pos hm0 hσ0)
        have h3 : (hexNat p : ℝ) / σ ^ 2 ≤ 4 * hexNat p := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 / 4 ≤ σ ^ 2 := by nlinarith [hσ.1]
          nlinarith
        calc |P.g' (hexNat p / σ)| * ((hexNat p : ℝ) / σ ^ 2)
            ≤ (P.C / (1 + hexNat p / σ) ^ 4) * (4 * hexNat p) :=
              mul_le_mul h2 h3 (by positivity) (by positivity)
          _ = 4 * ((hexNat p : ℝ) * (P.C / (1 + hexNat p / σ) ^ 4)) := by ring
          _ ≤ 4 * (16 * P.C / (1 + (hexNat p : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 4 * (16 * P.C) / (1 + (hexNat p : ℝ)) ^ 2 := by ring
  have hR : HasDerivAt (fun σ : ℝ => σ⁻¹ * ∑' p : ℤ × ℤ, P.g (hexNat p / σ))
      (-(∑' p : ℤ × ℤ, P.g (hexNat p)) + ∑' p : ℤ × ℤ, G' p 1) 1 := by
    have h := (hasDerivAt_inv (one_ne_zero (α := ℝ))).mul hR0
    refine h.congr_deriv ?_
    simp
  have heq : (fun σ : ℝ => ∑' p : ℤ × ℤ, P.f (σ * hexNat p)) =ᶠ[nhds 1]
      fun σ : ℝ => σ⁻¹ * ∑' p : ℤ × ℤ, P.g (hexNat p / σ) := by
    refine Filter.eventuallyEq_of_mem (hIo.mem_nhds h1I) (fun σ hσ => ?_)
    exact P.hex_poisson (by linarith [hσ.1])
  have h := hL.unique (hR.congr_of_eventuallyEq heq)
  have e : ∑' p : ℤ × ℤ, G' p 1 = -∑' p : ℤ × ℤ, (hexNat p : ℝ) * P.g' (hexNat p) := by
    rw [← tsum_neg]
    refine tsum_congr (fun p => ?_)
    simp only [hG']
    split
    · rename_i h0; rw [h0]; simp
    · simp only [one_pow, div_one]; ring
  rw [h, e, sub_eq_add_neg]

end RadialPair

end LJ
