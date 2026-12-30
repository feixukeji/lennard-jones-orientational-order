import LJLow.LatSum
import LJ.Gen.Rad
import LJ.Pair

/-!
# Radial functions given by a continuous transform with Gaussian decay

`K.F x = ∫ k(ξ) cos(2π⟨x, ξ⟩) dξ`.  We prove Poisson summation over the triangular lattice for
functions with decay `(1 + |x|)^{-r}`, `r > 2`, and Plancherel's identity for finite sums of
translates.
-/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace LJ.Low

open LJ
open OAI.SharpPlanar (b b_pos b_sq hexNat Node hexNode)

structure Ker where
  k : Plane → ℝ
  cont : Continuous k
  rad : ∀ ξ η : Plane, ‖ξ‖ = ‖η‖ → k ξ = k η
  C : ℝ
  c : ℝ
  c_pos : 0 < c
  bound : ∀ ξ, |k ξ| ≤ C * Real.exp (-c * ‖ξ‖ ^ 2)

namespace Ker

variable (K : Ker)

lemma C_nonneg : 0 ≤ K.C := by
  have := (abs_nonneg _).trans (K.bound 0)
  simpa using this

lemma k_neg (ξ : Plane) : K.k (-ξ) = K.k ξ := K.rad _ _ (norm_neg _)

/-- All moments are finite. -/
lemma integrable_mul {φ : Plane → ℝ} (hφ : AEStronglyMeasurable φ volume) {A : ℝ} {j : ℕ}
    (h : ∀ ξ, |φ ξ| ≤ A * (1 + ‖ξ‖ ^ 2) ^ j) : Integrable fun ξ => K.k ξ * φ ξ := by
  have hc : 0 < K.c / 2 := half_pos K.c_pos
  obtain ⟨E, hE, he⟩ := exp_le_decay hc j
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (h 0)
    simpa using this
  refine ((integrable_gaussian_plane hc).const_mul (K.C * E * A)).mono'
    (K.cont.aestronglyMeasurable.mul hφ) (Eventually.of_forall fun ξ => ?_)
  have h0 : 0 < (1 + ‖ξ‖ ^ 2) ^ j := by positivity
  have h1 := he (‖ξ‖ ^ 2) (sq_nonneg _)
  have h2 : Real.exp (-K.c * ‖ξ‖ ^ 2) =
      Real.exp (-(K.c / 2) * ‖ξ‖ ^ 2) * Real.exp (-(K.c / 2) * ‖ξ‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp := Real.exp_pos (-(K.c / 2) * ‖ξ‖ ^ 2)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |K.k ξ| * |φ ξ| ≤ K.C * Real.exp (-K.c * ‖ξ‖ ^ 2) * (A * (1 + ‖ξ‖ ^ 2) ^ j) :=
        mul_le_mul (K.bound ξ) (h ξ) (abs_nonneg _)
          (mul_nonneg K.C_nonneg (Real.exp_pos _).le)
    _ = K.C * A * Real.exp (-(K.c / 2) * ‖ξ‖ ^ 2) *
          (Real.exp (-(K.c / 2) * ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ j) := by rw [h2]; ring
    _ ≤ K.C * A * Real.exp (-(K.c / 2) * ‖ξ‖ ^ 2) * E := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg K.C_nonneg hA) hp.le)
        rwa [le_div_iff₀ h0] at h1
    _ = _ := by ring

lemma integrable_k : Integrable K.k := by
  have := K.integrable_mul (φ := fun _ => 1) (by fun_prop) (A := 1) (j := 0) (fun ξ => by simp)
  simpa using this

lemma integrable_bdd {φ : Plane → ℝ} (hφ : Continuous φ) (h : ∀ ξ, |φ ξ| ≤ 1) :
    Integrable fun ξ => K.k ξ * φ ξ :=
  K.integrable_mul hφ.aestronglyMeasurable (A := 1) (j := 0) (fun ξ => by simpa using h ξ)

/-- The function with transform `k`. -/
noncomputable def F (x : Plane) : ℝ := ∫ ξ, K.k ξ * Real.cos (2 * π * inner ℝ x ξ)

lemma integrable_cos (x : Plane) : Integrable fun ξ => K.k ξ * Real.cos (2 * π * inner ℝ x ξ) :=
  K.integrable_bdd (by fun_prop) fun _ => Real.abs_cos_le_one _

lemma integrable_sin (x : Plane) : Integrable fun ξ => K.k ξ * Real.sin (2 * π * inner ℝ x ξ) :=
  K.integrable_bdd (by fun_prop) fun _ => Real.abs_sin_le_one _

lemma integral_sin (x : Plane) : ∫ ξ, K.k ξ * Real.sin (2 * π * inner ℝ x ξ) = 0 := by
  have h := integral_neg_eq_self (fun ξ => K.k ξ * Real.sin (2 * π * inner ℝ x ξ)) volume
  have e : ∀ ξ : Plane, K.k (-ξ) * Real.sin (2 * π * inner ℝ x (-ξ)) =
      -(K.k ξ * Real.sin (2 * π * inner ℝ x ξ)) := fun ξ => by
    rw [K.k_neg, inner_neg_right, mul_neg, Real.sin_neg, mul_neg]
  simp_rw [e] at h
  rw [integral_neg] at h
  linarith

lemma F_fourier (x : Plane) : 𝓕 (fun ξ => (K.k ξ : ℂ)) x = (K.F x : ℂ) := by
  rw [Real.fourier_eq']
  have e : ∀ ξ : Plane, Complex.exp ((↑(-2 * π * inner ℝ ξ x) : ℂ) * Complex.I) • (K.k ξ : ℂ) =
      ((K.k ξ * Real.cos (2 * π * inner ℝ x ξ) : ℝ) : ℂ) -
        ((K.k ξ * Real.sin (2 * π * inner ℝ x ξ) : ℝ) : ℂ) * Complex.I := fun ξ => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, real_inner_comm,
      show -2 * π * inner ℝ x ξ = -(2 * π * inner ℝ x ξ) by ring, Real.cos_neg, Real.sin_neg,
      smul_eq_mul]
    push_cast; ring
  simp_rw [e]
  rw [integral_sub (K.integrable_cos x).ofReal ((K.integrable_sin x).ofReal.mul_const _),
    integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, K.integral_sin,
    Complex.ofReal_zero, zero_mul, sub_zero]
  rfl

lemma continuous_F : Continuous K.F := by
  have h : Continuous (𝓕 (fun ξ => (K.k ξ : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) K.integrable_k.ofReal
  exact (Complex.continuous_re.comp h).congr fun x => by
    simp only [Function.comp_apply]; rw [K.F_fourier, Complex.ofReal_re]

lemma F_isometry (A : Plane ≃ₗᵢ[ℝ] Plane) (x : Plane) : K.F (A x) = K.F x := by
  have h1 : (fun ξ => (K.k ξ : ℂ)) = (fun ξ => (K.k ξ : ℂ)) ∘ A := funext fun ξ => by
    simp only [Function.comp_apply]; rw [K.rad (A ξ) ξ (A.norm_map ξ)]
  have h2 := Real.fourier_comp_linearIsometry A (fun ξ => (K.k ξ : ℂ)) x
  rw [← h1, K.F_fourier, K.F_fourier] at h2
  exact_mod_cast h2.symm

lemma F_neg (x : Plane) : K.F (-x) = K.F x := by
  have := K.F_isometry (LinearIsometryEquiv.neg ℝ) x
  simpa using this

lemma F_sub_comm (x y : Plane) : K.F (x - y) = K.F (y - x) := by rw [← K.F_neg, neg_sub]

lemma F_rad {x y : Plane} (h : ‖x‖ = ‖y‖) : K.F x = K.F y := by
  have h1 := Submodule.reflection_sub (F := Plane) h
  have h2 := K.F_isometry (Submodule.reflection (ℝ ∙ (x - y))ᗮ) x
  rw [h1] at h2
  exact h2.symm

lemma abs_F_le (x : Plane) : |K.F x| ≤ ∫ ξ, |K.k ξ| := by
  refine (norm_integral_le_integral_norm (fun ξ => K.k ξ * Real.cos (2 * π * inner ℝ x ξ))).trans
    (integral_mono (K.integrable_cos x).norm K.integrable_k.norm fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The value at the origin. -/
lemma F_zero : K.F 0 = ∫ ξ, K.k ξ := by unfold F; simp

/-! ### Quadratic forms -/

/-- The squared modulus of `∑ c_j e^{2πi⟨u_j, ξ⟩}`. -/
noncomputable def sf {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) (ξ : Plane) : ℝ :=
  (∑ j, c j * Real.cos (2 * π * inner ℝ (u j) ξ)) ^ 2 +
    (∑ j, c j * Real.sin (2 * π * inner ℝ (u j) ξ)) ^ 2

lemma sf_nonneg {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) (ξ : Plane) : 0 ≤ sf c u ξ := by
  unfold sf; positivity

lemma continuous_sf {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) : Continuous (sf c u) := by
  unfold sf; fun_prop

lemma sf_eq {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) (ξ : Plane) :
    sf c u ξ = ∑ i, ∑ j, c i * c j * Real.cos (2 * π * inner ℝ (u i - u j) ξ) := by
  unfold sf
  rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_left, mul_sub, Real.cos_sub]; ring

lemma sf_le {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) (ξ : Plane) :
    sf c u ξ ≤ (∑ j, |c j|) ^ 2 := by
  rw [sf_eq, pow_two, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

lemma integrable_sf {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) :
    Integrable fun ξ => K.k ξ * sf c u ξ :=
  K.integrable_mul (continuous_sf c u).aestronglyMeasurable (A := (∑ j, |c j|) ^ 2) (j := 0)
    (fun ξ => by rw [abs_of_nonneg (sf_nonneg _ _ _), pow_zero, mul_one]; exact sf_le c u ξ)

theorem quad_eq {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) :
    ∑ i, ∑ j, c i * c j * K.F (u i - u j) = ∫ ξ, K.k ξ * sf c u ξ := by
  have e : ∀ ξ, K.k ξ * sf c u ξ =
      ∑ i, ∑ j, c i * c j * (K.k ξ * Real.cos (2 * π * inner ℝ (u i - u j) ξ)) := fun ξ => by
    rw [sf_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (K.integrable_cos (u i - u j)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (K.integrable_cos (u i - u j)).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; rfl

lemma quad_nonneg (hk : ∀ ξ, 0 ≤ K.k ξ) {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) :
    0 ≤ ∑ i, ∑ j, c i * c j * K.F (u i - u j) := by
  rw [K.quad_eq]
  exact integral_nonneg fun ξ => mul_nonneg (hk ξ) (sf_nonneg _ _ _)

/-! ### Poisson summation -/

/-- The scaled Gaussian average of `k`. -/
noncomputable def av (ε : ℝ) (ξ : Plane) : ℝ :=
  ∫ ζ : Plane, K.k (ξ + Real.sqrt ε • ζ) * (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2))

lemma gauss_one : ∫ ζ : Plane, π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2) = 1 := by
  rw [integral_const_mul, integral_gaussian_plane (by positivity)]
  field_simp

/-- A quartic bound, uniform for small shifts. -/
lemma av_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ ξ ζ : Plane,
    |K.k (ξ + Real.sqrt ε • ζ)| ≤ D / (1 + ‖ξ‖ ^ 2) ^ 2 * (1 + ‖ζ‖ ^ 2) ^ 2 := by
  obtain ⟨E, hE, he⟩ := exp_le_decay K.c_pos 2
  refine ⟨K.C * E * 4, mul_nonneg (mul_nonneg K.C_nonneg hE) (by norm_num), fun ε h0 h1 ξ ζ => ?_⟩
  set y := ξ + Real.sqrt ε • ζ with hy
  have h2 := (K.bound y).trans (mul_le_mul_of_nonneg_left (he (‖y‖ ^ 2) (sq_nonneg _)) K.C_nonneg)
  refine h2.trans ?_
  have h3 : 1 + ‖ξ‖ ^ 2 ≤ 2 * ((1 + ‖y‖ ^ 2) * (1 + ‖ζ‖ ^ 2)) := by
    have h4 : ‖ξ‖ ≤ ‖y‖ + ‖ζ‖ := by
      have h5 : ξ = y - Real.sqrt ε • ζ := by rw [hy]; abel
      have h6 : ‖Real.sqrt ε • ζ‖ ≤ ‖ζ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr h1)
      calc ‖ξ‖ = ‖y - Real.sqrt ε • ζ‖ := by rw [← h5]
        _ ≤ ‖y‖ + ‖Real.sqrt ε • ζ‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖y‖ - ‖ζ‖), mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖ζ‖)]
  have h8 := pow_le_pow_left₀ (by positivity) h3 2
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg K.C_nonneg hE)
  calc K.C * E * (1 + ‖ξ‖ ^ 2) ^ 2 ≤ K.C * E * (2 * ((1 + ‖y‖ ^ 2) * (1 + ‖ζ‖ ^ 2))) ^ 2 := h9
    _ = _ := by ring

lemma integrable_quart_gauss :
    Integrable fun ζ : Plane => (1 + ‖ζ‖ ^ 2) ^ 2 * (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2)) := by
  set G : Ker := ⟨fun ζ => π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2), by fun_prop,
    fun ξ η h => by simp only [h], π, π ^ 2, by positivity, fun ξ => by
      rw [abs_of_nonneg (by positivity)]⟩ with hG
  have := G.integrable_mul (φ := fun ζ => (1 + ‖ζ‖ ^ 2) ^ 2) (by fun_prop) (A := 1) (j := 2)
    (fun ξ => by rw [abs_of_nonneg (by positivity), one_mul])
  exact this.congr (Eventually.of_forall fun ζ => mul_comm _ _)

lemma abs_av_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ ξ : Plane,
    |K.av ε ξ| ≤ D / (1 + ‖ξ‖ ^ 2) ^ 2 := by
  obtain ⟨D, hD, h⟩ := K.av_bound
  set J := ∫ ζ : Plane, (1 + ‖ζ‖ ^ 2) ^ 2 * (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun ζ => by positivity
  refine ⟨D * J, mul_nonneg hD hJ0, fun ε h0 h1 ξ => ?_⟩
  have h2 : |K.av ε ξ| ≤ ∫ ζ : Plane, D / (1 + ‖ξ‖ ^ 2) ^ 2 *
      ((1 + ‖ζ‖ ^ 2) ^ 2 * (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2))) := by
    rw [← Real.norm_eq_abs]
    unfold av
    refine norm_integral_le_of_norm_le (integrable_quart_gauss.const_mul _)
      (Eventually.of_forall fun ζ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h3 : 0 ≤ π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2) := by positivity
    exact (mul_le_mul_of_nonneg_right (h ε h0 h1 ξ ζ) h3).trans_eq (by ring)
  rw [integral_const_mul] at h2
  exact h2.trans (le_of_eq (by ring))

lemma tendsto_av (ξ : Plane) : Tendsto (fun ε => K.av ε ξ) (𝓝[>] 0) (𝓝 (K.k ξ)) := by
  obtain ⟨D, hD, h⟩ := K.av_bound
  have e : K.k ξ = ∫ ζ : Plane, K.k ξ * (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2)) := by
    rw [integral_const_mul, gauss_one, mul_one]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ζ => D / (1 + ‖ξ‖ ^ 2) ^ 2 * ((1 + ‖ζ‖ ^ 2) ^ 2 * (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2))))
    (Eventually.of_forall fun ε => ?_) ?_ (integrable_quart_gauss.const_mul _)
    (Eventually.of_forall fun ζ => ?_)
  · exact ((K.cont.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, h1] with ε h0 h1
    refine Eventually.of_forall fun ζ => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h3 : 0 ≤ π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2) := by positivity
    exact (mul_le_mul_of_nonneg_right (h ε (le_of_lt h0) h1 ξ ζ) h3).trans_eq (by ring)
  · have h2 : Continuous fun ε : ℝ => K.k (ξ + Real.sqrt ε • ζ) *
        (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2)) :=
      (K.cont.comp (by fun_prop)).mul continuous_const
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h3

/-- The Gaussian cutoff of `F`. -/
noncomputable def cut (ε : ℝ) (x : Plane) : ℝ := K.F x * Real.exp (-ε * ‖x‖ ^ 2)

lemma fourier_cut {ε : ℝ} (hε : 0 < ε) (ξ : Plane) :
    𝓕 (fun x => (K.cut ε x : ℂ)) ξ = (K.av ε ξ : ℂ) := by
  set G : Plane → ℂ := fun x => Complex.exp (-(ε : ℂ) * ‖x‖ ^ 2 +
    2 * π * Complex.I * (inner ℝ (-ξ) x : ℝ)) with hG
  have hεr : 0 < (ε : ℂ).re := by simpa using hε
  have hGi : Integrable G := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hεr (2 * π * Complex.I) (-ξ)
    exact this
  have h1 : 𝓕 (fun x => (K.cut ε x : ℂ)) ξ = ∫ x, 𝓕 (fun ξ => (K.k ξ : ℂ)) x • G x := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [K.F_fourier, hG]
    dsimp only
    unfold cut
    rw [Complex.exp_add, inner_neg_left, real_inner_comm, smul_eq_mul, smul_eq_mul]
    push_cast
    have e : Complex.exp (2 * π * Complex.I * -(inner ℝ ξ x : ℝ)) =
        Complex.exp (-2 * π * (inner ℝ ξ x : ℝ) * Complex.I) := by congr 1; ring
    rw [e]; ring
  have h2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Plane) (μ := volume)
    (ν := volume) (f := fun ξ => (K.k ξ : ℂ)) (g := G) Real.continuous_fourierChar
    continuous_inner K.integrable_k.ofReal hGi
  have h3 : ∀ η, 𝓕 G η = ((π / ε * Real.exp (-π ^ 2 * ‖ξ + η‖ ^ 2 / ε) : ℝ) : ℂ) := fun η => by
    have h4 := fourier_gaussian_innerProductSpace' hεr (-ξ) η
    have h5 : ((Module.finrank ℝ Plane : ℂ) / 2) = 1 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [h5, Complex.cpow_one] at h4
    rw [hG]
    refine h4.trans ?_
    have h6 : ‖-ξ - η‖ = ‖ξ + η‖ := by rw [← norm_neg]; congr 1; abel
    rw [h6]; push_cast; rfl
  rw [h1]
  have h7 : ∫ x, 𝓕 (fun ξ => (K.k ξ : ℂ)) x • G x = ∫ η, (K.k η : ℂ) • 𝓕 G η := by
    refine h2.trans ?_
    rw [flip_innerₗ]; rfl
  rw [h7]
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h8 := Measure.integral_comp_smul (volume : Measure Plane)
    (fun η => (K.k (-ξ + η) : ℂ) * ((π / ε * Real.exp (-π ^ 2 * ‖η‖ ^ 2 / ε) : ℝ) : ℂ)) (Real.sqrt ε)
  have hd : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [hd, abs_of_pos (inv_pos.mpr (pow_pos hs 2)), Real.sq_sqrt hε.le] at h8
  have h9 : ∫ η, (K.k η : ℂ) • 𝓕 G η = ∫ η,
      (K.k (-ξ + η) : ℂ) * ((π / ε * Real.exp (-π ^ 2 * ‖η‖ ^ 2 / ε) : ℝ) : ℂ) := by
    rw [← integral_add_left_eq_self (fun η => (K.k η : ℂ) • 𝓕 G η) (-ξ)]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    rw [h3, smul_eq_mul, add_neg_cancel_left]
  rw [h9]
  have h10 : ∫ η, (K.k (-ξ + η) : ℂ) * ((π / ε * Real.exp (-π ^ 2 * ‖η‖ ^ 2 / ε) : ℝ) : ℂ) =
      (ε : ℂ) * ∫ ζ : Plane, (K.k (-ξ + Real.sqrt ε • ζ) : ℂ) *
        ((π / ε * Real.exp (-π ^ 2 * ‖Real.sqrt ε • ζ‖ ^ 2 / ε) : ℝ) : ℂ) := by
    rw [h8, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne',
      Complex.ofReal_one, one_mul]
  rw [h10, ← integral_const_mul]
  unfold av
  rw [← integral_complex_ofReal,
    ← integral_neg_eq_self (fun ζ : Plane => (((K.k (ξ + Real.sqrt ε • ζ) *
      (π * Real.exp (-π ^ 2 * ‖ζ‖ ^ 2)) : ℝ)) : ℂ)) volume]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  have e1 : K.k (ξ + Real.sqrt ε • -ζ) = K.k (-ξ + Real.sqrt ε • ζ) := by
    rw [← K.k_neg]; congr 1; rw [smul_neg]; abel
  have e2 : -π ^ 2 * ‖Real.sqrt ε • ζ‖ ^ 2 / ε = -π ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hs.le, Real.sq_sqrt hε.le]; field_simp
  rw [e1, e2, norm_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- The lattice `triPoint ℓ` as a basis lattice. -/
lemma lvec_tri {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin 2 → ℤ) :
    lvec (tbasis (ℓ * Real.sqrt b) (mul_pos hℓ sqrt_b_pos).ne') n =
      -triPoint ℓ (Local.negPair n) := by
  rw [lvec_tbasis, Local.negPair_apply, Local.triPoint_neg, neg_neg, mul_smul,
    Local.sqrt_b_smul_hexPoint, ← Local.triPoint_smul]

/-- Poisson summation over the triangular lattice if `k` vanishes at the nonzero dual vectors. -/
theorem poisson {ℓ : ℝ} (hℓ : 0 < ℓ) {D r : ℝ} (hr : 2 < r) (hdec : ∀ x, |K.F x| ≤ D * dcy r x)
    (hdual : ∀ ξ, (∃ n : Node, ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 = n.val) → K.k ξ = 0) (z : Plane) :
    HasSum (fun p : ℤ × ℤ => K.F (z - triPoint ℓ p)) ((ℓ ^ 2 * b)⁻¹ * K.k 0) := by
  have hb := b_pos
  have hsb := sqrt_b_pos
  set t := ℓ * Real.sqrt b with ht
  have ht0 : 0 < t := mul_pos hℓ hsb
  have ht2 : t ^ 2 = ℓ ^ 2 * b := by rw [ht, mul_pow, Real.sq_sqrt hb.le]
  set B := tbasis t ht0.ne' with hB
  have hs : Summable fun p : ℤ × ℤ => |K.F (z - triPoint ℓ p)| :=
    Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => hdec _)
      ((summable_dcy hℓ hr z).mul_left D)
  refine hs.of_abs.hasSum_iff.mpr ?_
  obtain ⟨D1, hD1, hav⟩ := K.abs_av_le
  -- the identity for the cut functions
  have key : ∀ ε, 0 < ε → ε ≤ 1 → ((∑' p : ℤ × ℤ, K.cut ε (z - triPoint ℓ p) : ℝ) : ℂ) =
      ((covol B)⁻¹ : ℝ) * ∑' q : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ)) * (K.av ε (dvec B q) : ℂ) := by
    intro ε hε hε1
    obtain ⟨E, hE, he⟩ := exp_le_decay hε 2
    have h1 : QuadDecay fun x => (K.cut ε x : ℂ) := by
      refine ⟨(∫ ξ, |K.k ξ|) * E, fun x => ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold cut
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_div_assoc]
      exact mul_le_mul (K.abs_F_le x) (he _ (sq_nonneg _)) (Real.exp_pos _).le
        (integral_nonneg fun _ => abs_nonneg _)
    have h2 : QuadDecay (𝓕 fun x => (K.cut ε x : ℂ)) := ⟨D1, fun ξ => by
      rw [K.fourier_cut hε, Complex.norm_real, Real.norm_eq_abs]; exact hav ε hε.le hε1 ξ⟩
    have h3 : Continuous fun x => (K.cut ε x : ℂ) :=
      Complex.continuous_ofReal.comp (K.continuous_F.mul (by fun_prop))
    have h4 := (poisson_lattice B _ h3 h1 h2 z).2.2
    simp_rw [K.fourier_cut hε] at h4
    rw [← h4, Complex.ofReal_tsum, ← Local.negPair.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [hB, lvec_tri hℓ, sub_eq_add_neg]
  -- limits
  have h01 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (one_pos (α := ℝ)))]
      with ε h0 h1
    exact ⟨h0, h1⟩
  have l1 : Tendsto (fun ε => ∑' p : ℤ × ℤ, K.cut ε (z - triPoint ℓ p)) (𝓝[>] 0)
      (𝓝 (∑' p : ℤ × ℤ, K.F (z - triPoint ℓ p))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun p => ?_) ?_
    · have h1 : Continuous fun ε => K.cut ε (z - triPoint ℓ p) := by unfold cut; fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [cut] using h2
    · filter_upwards [h01] with ε hε p
      unfold cut
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [Real.exp_le_one_iff]
      nlinarith [hε.1, sq_nonneg ‖z - triPoint ℓ p‖]
  have hdv : ∀ q : Fin 2 → ℤ, q ≠ 0 → K.k (dvec B q) = 0 := fun q hq => by
    have h1 : dualIndex q ≠ 0 := by
      intro h0
      refine hq (dualIndex.injective ?_)
      rw [h0]; rfl
    refine hdual _ ⟨hexNode _ h1, ?_⟩
    have h2 := norm_dvec_tbasis t ht0.ne' q
    rw [ht2] at h2
    calc ℓ ^ 2 * b ^ 2 * ‖dvec B q‖ ^ 2 = ℓ ^ 2 * b * (b * ‖dvec B q‖ ^ 2) := by ring
      _ = _ := by rw [h2]; field_simp; rfl
  have hsum : Summable fun q : Fin 2 → ℤ => D1 / (1 + ‖dvec B q‖ ^ 2) ^ 2 := by
    have h1 : QuadDecay fun ξ : Plane => ((D1 / (1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) := ⟨D1, fun ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩
    have h2 := (summable_dvec B h1).norm
    refine h2.congr fun q => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have l2 : Tendsto (fun ε => ∑' q : Fin 2 → ℤ,
      Complex.exp (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ)) * (K.av ε (dvec B q) : ℂ))
      (𝓝[>] 0) (𝓝 (∑' q : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ)) * (K.k (dvec B q) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun q => ?_) ?_
    · exact ((Complex.continuous_ofReal.tendsto _).comp (K.tendsto_av _)).const_mul _
    · filter_upwards [h01] with ε hε q
      have e : (2 * π * Complex.I * (inner ℝ z (dvec B q) : ℝ) : ℂ) =
          ((2 * π * inner ℝ z (dvec B q) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hav ε hε.1.le hε.2 _
  have l3 := l2.const_mul (((covol B)⁻¹ : ℝ) : ℂ)
  have l4 := (Complex.continuous_ofReal.tendsto _).comp l1
  have l5 := tendsto_nhds_unique (l4.congr' (h01.mono fun ε hε => key ε hε.1 hε.2)) l3
  have h0 : dvec B 0 = 0 := by
    have : icast 0 = 0 := by funext i; simp [icast]
    rw [dvec, this, Matrix.mulVec_zero]; rfl
  rw [tsum_eq_single (0 : Fin 2 → ℤ) fun q hq => by rw [hdv q hq, Complex.ofReal_zero, mul_zero], h0,
    inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hB, covol_tbasis,
    ht2] at l5
  exact_mod_cast l5

/-! ### Plancherel for finite sums of translates -/

/-- The kernel with the square of the transform. -/
noncomputable def sqr : Ker where
  k ξ := K.k ξ ^ 2
  cont := K.cont.pow 2
  rad ξ η h := by rw [K.rad ξ η h]
  C := K.C ^ 2
  c := 2 * K.c
  c_pos := by linarith [K.c_pos]
  bound ξ := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (K.bound ξ) 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

lemma integrable_F {D r : ℝ} (hr : 2 < r) (hdec : ∀ x, |K.F x| ≤ D * dcy r x) :
    Integrable K.F := by
  have h1 : Integrable fun x : Plane => dcy r x := integrable_one_add_norm (by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hr)
  exact (h1.const_mul D).mono' K.continuous_F.aestronglyMeasurable
    (Eventually.of_forall fun x => hdec x)

/-- The transform of `F`. -/
lemma fourier_F (hi : Integrable K.F) (ξ : Plane) : 𝓕 (fun x => (K.F x : ℂ)) ξ = (K.k ξ : ℂ) := by
  have e : (fun x => (K.F x : ℂ)) = 𝓕 fun ξ => (K.k ξ : ℂ) := funext fun x => (K.F_fourier x).symm
  have hc : Continuous fun ξ => (K.k ξ : ℂ) := Complex.continuous_ofReal.comp K.cont
  have h1 := hc.fourierInv_fourier_eq K.integrable_k.ofReal (by rw [← e]; exact hi.ofReal)
  have h2 := congrFun h1 (-ξ)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, ← e, K.k_neg] at h2
  exact h2

lemma sqr_F (hi : Integrable K.F) (u v : Plane) :
    Integrable (fun x => K.F (x - u) * K.F (x - v)) ∧
      ∫ x, K.F (x - u) * K.F (x - v) = K.sqr.F (u - v) := by
  have hbd : ∀ w, Integrable fun x => K.F x * K.F (x - w) := fun w =>
    hi.mul_bdd (c := ∫ ξ, |K.k ξ|) (K.continuous_F.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x => K.abs_F_le _)
  have h0 : ∀ x, K.F (x - u) * K.F (x - v) = (fun x => K.F x * K.F (x - (v - u))) (x - u) :=
    fun x => by dsimp only; rw [sub_sub_sub_cancel_right]
  refine ⟨by simp_rw [h0]; exact (hbd (v - u)).comp_sub_right u, ?_⟩
  simp_rw [h0]
  rw [integral_sub_right_eq_self (fun x => K.F x * K.F (x - (v - u)))]
  set w := v - u with hw
  have hFi : Integrable fun x => (K.F (x - w) : ℂ) := (hi.comp_sub_right w).ofReal
  have h2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Plane) (μ := volume)
    (ν := volume) (f := fun ξ => (K.k ξ : ℂ)) (g := fun x => (K.F (x - w) : ℂ))
    Real.continuous_fourierChar continuous_inner K.integrable_k.ofReal hFi
  rw [flip_innerₗ] at h2
  change ∫ x, 𝓕 (fun ξ => (K.k ξ : ℂ)) x • (K.F (x - w) : ℂ) =
    ∫ ξ, (K.k ξ : ℂ) • 𝓕 (fun x => (K.F (x - w) : ℂ)) ξ at h2
  have h3 : ∀ ξ, 𝓕 (fun x => (K.F (x - w) : ℂ)) ξ =
      Complex.exp ((↑(-2 * π * inner ℝ w ξ) : ℂ) * Complex.I) * (K.k ξ : ℂ) := fun ξ => by
    rw [← K.fourier_F hi ξ, Real.fourier_eq', Real.fourier_eq',
      ← integral_sub_right_eq_self (fun x => Complex.exp ((↑(-2 * π * inner ℝ x ξ) : ℂ) *
        Complex.I) • (K.F x : ℂ)) w, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, inner_sub_left x w ξ]
    congr 2; push_cast; ring
  have h4 : ((∫ x, K.F x * K.F (x - w) : ℝ) : ℂ) = (K.sqr.F (-w) : ℂ) := by
    rw [← integral_complex_ofReal]
    have e1 : ∀ x, ((K.F x * K.F (x - w) : ℝ) : ℂ) =
        𝓕 (fun ξ => (K.k ξ : ℂ)) x • (K.F (x - w) : ℂ) := fun x => by
      rw [K.F_fourier, smul_eq_mul, Complex.ofReal_mul]
    simp_rw [e1]
    rw [h2, K.sqr.F_neg, ← K.sqr.F_fourier, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [h3, smul_eq_mul, smul_eq_mul, real_inner_comm w ξ]
    change _ = _ * ((K.k ξ ^ 2 : ℝ) : ℂ)
    push_cast; ring
  have h5 : u - v = -w := by rw [hw]; abel
  rw [h5]
  exact_mod_cast h4

/-- Plancherel: the square of a finite sum of translates. -/
theorem plancherel (hi : Integrable K.F) {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Plane) :
    Integrable (fun x => (∑ j, c j * K.F (x - u j)) ^ 2) ∧
      ∫ x, (∑ j, c j * K.F (x - u j)) ^ 2 = ∑ i, ∑ j, c i * c j * K.sqr.F (u i - u j) := by
  have e : ∀ x, (∑ j, c j * K.F (x - u j)) ^ 2 =
      ∑ i, ∑ j, c i * c j * (K.F (x - u i) * K.F (x - u j)) := fun x => by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  have h1 : ∀ i j, Integrable fun x => c i * c j * (K.F (x - u i) * K.F (x - u j)) := fun i j =>
    (K.sqr_F hi (u i) (u j)).1.const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (K.sqr_F hi (u i) (u j)).2]

/-- The quadratic form of `K` dominates the square integral for a kernel `G` with `G² ≤ K`. -/
theorem quad_ge (G : Ker) (hi : Integrable G.F) (hG : ∀ ξ, G.k ξ ^ 2 ≤ K.k ξ) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (u : ι → Plane) :
    ∫ x, (∑ j, c j * G.F (x - u j)) ^ 2 ≤ ∑ i, ∑ j, c i * c j * K.F (u i - u j) := by
  rw [(G.plancherel hi c u).2, K.quad_eq, G.sqr.quad_eq]
  exact integral_mono (G.sqr.integrable_sf c u) (K.integrable_sf c u) fun ξ =>
    mul_le_mul_of_nonneg_right (hG ξ) (sf_nonneg _ _ _)

end Ker

end LJ.Low
