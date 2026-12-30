import LJ.Mix.Theta
import LJ.Cert.TauEnv

/-!
# The one-parameter family of potentials and its minorants

`phi τ s = ∂_τ (e^{-τs} / M(τ))`, `M(τ) = τ ∑_{v ≠ 0} |v|² e^{-τ|v|²}`.  For every `τ > 0` there is a
radial pair `(f, g)` with `f ≤ phi τ`, `g ≥ 0`, `g(0) = 0` and `f(0) = -∑_{v ≠ 0} phi τ (|v|²)`.
-/

open MeasureTheory Set
open scoped Real FourierTransform

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat h Node CardinalData hexNode)
open LJCheck (tgJ dirA dirB dualA dualN dualN' HJ Sol dirFree dualFree)

/-! ### Operations on radial pairs -/

lemma fourier_const_mul' (c : ℂ) (F : Plane → ℂ) (ξ : Plane) :
    𝓕 (fun x => c * F x) ξ = c * 𝓕 F ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

lemma tsum_split {F : ℤ × ℤ → ℝ} (hF : Summable F) : ∑' p, F p = F 0 + ∑' p : NZ, F p.1 := by
  have := hF.sum_add_tsum_subtype_compl {(0 : ℤ × ℤ)}
  rw [Finset.sum_singleton] at this
  rw [← this]
  congr 1
  exact (Equiv.subtypeEquivRight (fun p => by simp)).tsum_eq (fun p : NZ => F p.1)

namespace RadialPair

/-- `P + c Q`. -/
noncomputable def addMul (P Q : RadialPair) (c : ℝ) : RadialPair where
  f s := P.f s + c * Q.f s
  f' s := P.f' s + c * Q.f' s
  g y := P.g y + c * Q.g y
  g' y := P.g' y + c * Q.g' y
  deriv_f s := (P.deriv_f s).add ((Q.deriv_f s).const_mul c)
  deriv_g y hy := (P.deriv_g y hy).add ((Q.deriv_g y hy).const_mul c)
  C := P.C + |c| * Q.C
  bound_f s hs := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_div, mul_div_assoc]
    exact add_le_add (P.bound_f s hs) (mul_le_mul_of_nonneg_left (Q.bound_f s hs) (abs_nonneg _))
  bound_f' s hs := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_div, mul_div_assoc]
    exact add_le_add (P.bound_f' s hs) (mul_le_mul_of_nonneg_left (Q.bound_f' s hs) (abs_nonneg _))
  bound_g s hs := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_div, mul_div_assoc]
    exact add_le_add (P.bound_g s hs) (mul_le_mul_of_nonneg_left (Q.bound_g s hs) (abs_nonneg _))
  bound_g' s hs := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_div, mul_div_assoc]
    exact add_le_add (P.bound_g' s hs) (mul_le_mul_of_nonneg_left (Q.bound_g' s hs) (abs_nonneg _))
  fourier ξ := by
    have e : (fun x : Plane => ((P.f (b * ‖x‖ ^ 2) + c * Q.f (b * ‖x‖ ^ 2) : ℝ) : ℂ)) =
        fun x => P.fx x + (c : ℂ) * Q.fx x := by
      funext x; simp [fx]
    rw [e, OAI.SharpPlanar.fourier_add_integrable P.integrable_fx (Q.integrable_fx.const_mul _),
      fourier_const_mul', congrFun P.fourier_fx ξ, congrFun Q.fourier_fx ξ]
    push_cast; ring

/-- The two values at the origin, for a pair which touches `φ` at the nodes. -/
theorem origin_of_nodes (P : RadialPair) {φ φ' : ℝ → ℝ} (cf : ∀ n : Node, P.f n.val = φ n.val)
    (cf' : ∀ n : Node, P.f' n.val = φ' n.val) (cg : ∀ n : Node, P.g n.val = 0)
    (cg' : ∀ n : Node, P.g' n.val = 0) :
    P.g 0 = -∑' p : NZ, (hexNat p.1 : ℝ) * φ' (hexNat p.1) ∧
      P.f 0 = P.g 0 - ∑' p : NZ, φ (hexNat p.1) := by
  classical
  have h00 : hexNat (0 : ℤ × ℤ) = 0 := by decide
  have hval := P.poisson_value
  have hder := P.poisson_deriv
  rw [tsum_split P.summable_f_hex, tsum_split P.summable_g_hex] at hval
  rw [tsum_split P.summable_mf', tsum_split P.summable_g_hex, tsum_split P.summable_mg'] at hder
  simp only [h00, Nat.cast_zero, zero_mul, zero_add] at hval hder
  have s1 : ∀ p : NZ, P.f (hexNat p.1) = φ (hexNat p.1) := fun p => cf (hexNode p.1 p.2)
  have s2 : ∀ p : NZ, P.g (hexNat p.1) = 0 := fun p => cg (hexNode p.1 p.2)
  have s3 : ∀ p : NZ, P.f' (hexNat p.1) = φ' (hexNat p.1) := fun p => cf' (hexNode p.1 p.2)
  have s4 : ∀ p : NZ, P.g' (hexNat p.1) = 0 := fun p => cg' (hexNode p.1 p.2)
  simp only [s1, s2, s3, s4, mul_zero, tsum_zero, add_zero] at hval hder
  exact ⟨by linarith, by linarith⟩

end RadialPair

/-! ### Gaussians times affine functions -/

lemma lin_exp_decay {c : ℝ} (hc : 0 < c) (k : ℕ) : ∃ E, 0 ≤ E ∧ ∀ α β s : ℝ, 0 ≤ s →
    |(α + β * s) * Real.exp (-c * s)| ≤ (|α| + |β|) * E / (1 + s) ^ k := by
  obtain ⟨E, hE, he⟩ := exp_le_decay hc (k + 1)
  refine ⟨E, hE, fun α β s hs => ?_⟩
  have h1 : |α + β * s| ≤ (|α| + |β|) * (1 + s) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hs]
    nlinarith [abs_nonneg α, abs_nonneg β, mul_nonneg (abs_nonneg α) hs]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul h1 (he s hs) (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ]; field_simp

section expPair

variable (τ α β : ℝ)

noncomputable def ef (s : ℝ) : ℝ := (α + β * s) * Real.exp (-τ * s)
noncomputable def ef' (s : ℝ) : ℝ := (β - τ * α + -(τ * β) * s) * Real.exp (-τ * s)
/-- The profile of the transform. -/
noncomputable def eg (y : ℝ) : ℝ :=
  (kappa / τ * (α + β / τ) + -(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) * y) *
    Real.exp (-(kappa ^ 2 / τ) * y)
noncomputable def eg' (y : ℝ) : ℝ :=
  (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) - kappa ^ 2 / τ * (kappa / τ * (α + β / τ)) +
    -(kappa ^ 2 / τ * -(kappa / τ * (β / τ) * (kappa ^ 2 / τ))) * y) *
    Real.exp (-(kappa ^ 2 / τ) * y)

lemma hasDerivAt_ef (s : ℝ) : HasDerivAt (ef τ α β) (ef' τ α β s) s := by
  have h1 := ((hasDerivAt_id' s).const_mul β).const_add α
  have h2 := hasDerivAt_exp_lin (-τ) s
  refine (h1.mul h2).congr_deriv ?_
  unfold ef'; ring

lemma eg_eq : eg τ α β = ef (kappa ^ 2 / τ) (kappa / τ * (α + β / τ))
    (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))) := rfl

lemma eg'_eq : eg' τ α β = ef' (kappa ^ 2 / τ) (kappa / τ * (α + β / τ))
    (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))) := rfl

variable {τ}

lemma ef_fourier (hτ : 0 < τ) (ξ : Plane) :
    𝓕 (fun x : Plane => (ef τ α β (b * ‖x‖ ^ 2) : ℂ)) ξ = (eg τ α β (b * ‖ξ‖ ^ 2) : ℂ) := by
  have hc : 0 < τ * b := mul_pos hτ b_pos
  have e : (fun x : Plane => (ef τ α β (b * ‖x‖ ^ 2) : ℂ)) = fun x : Plane =>
      (α : ℂ) * ((Real.exp (-(τ * b) * ‖x‖ ^ 2) : ℝ) : ℂ) +
        ((β * b : ℝ) : ℂ) * ((‖x‖ ^ 2 * Real.exp (-(τ * b) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    funext x
    unfold ef
    rw [show -τ * (b * ‖x‖ ^ 2) = -(τ * b) * ‖x‖ ^ 2 by ring]
    push_cast; ring
  have i1 : Integrable (fun x : Plane => (α : ℂ) * ((Real.exp (-(τ * b) * ‖x‖ ^ 2) : ℝ) : ℂ)) :=
    (integrable_gaussian_plane hc).ofReal.const_mul _
  have i2 : Integrable (fun x : Plane =>
      ((β * b : ℝ) : ℂ) * ((‖x‖ ^ 2 * Real.exp (-(τ * b) * ‖x‖ ^ 2) : ℝ) : ℂ)) :=
    (integrable_sq_gaussian hc).ofReal.const_mul _
  rw [e, OAI.SharpPlanar.fourier_add_integrable i1 i2, fourier_const_mul', fourier_const_mul',
    fourier_gaussian_real hc, fourier_sq_gaussian hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  have hb := b_pos.ne'
  have e2 : -(π ^ 2 * ‖ξ‖ ^ 2) / (τ * b) = -(kappa ^ 2 / τ) * (b * ‖ξ‖ ^ 2) := by
    unfold kappa; field_simp
  unfold eg
  rw [e2]
  unfold kappa
  field_simp
  ring

/-- The pair of a Gaussian times an affine function of `s`. -/
noncomputable def expPair (hτ : 0 < τ) : RadialPair where
  f := ef τ α β
  f' := ef' τ α β
  g := eg τ α β
  g' := eg' τ α β
  deriv_f := hasDerivAt_ef τ α β
  deriv_g y _ := hasDerivAt_ef (kappa ^ 2 / τ) _ _ y
  C := (|α| + |β|) * Classical.choose (lin_exp_decay hτ 3) +
    (|β - τ * α| + |-(τ * β)|) * Classical.choose (lin_exp_decay hτ 4) +
    (|kappa / τ * (α + β / τ)| + |-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))|) *
      Classical.choose (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 3) +
    (|-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) - kappa ^ 2 / τ * (kappa / τ * (α + β / τ))| +
      |-(kappa ^ 2 / τ * -(kappa / τ * (β / τ) * (kappa ^ 2 / τ)))|) *
      Classical.choose (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 4)
  bound_f s hs := by
    have h1 := Classical.choose_spec (lin_exp_decay hτ 3)
    have h2 := Classical.choose_spec (lin_exp_decay hτ 4)
    have h3 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 3)
    have h4 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 4)
    refine (h1.2 α β s hs).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have := mul_nonneg (add_nonneg (abs_nonneg (β - τ * α)) (abs_nonneg (-(τ * β)))) h2.1
    have := mul_nonneg (add_nonneg (abs_nonneg (kappa / τ * (α + β / τ)))
      (abs_nonneg (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))))) h3.1
    have := mul_nonneg (add_nonneg (abs_nonneg (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) -
      kappa ^ 2 / τ * (kappa / τ * (α + β / τ))))
      (abs_nonneg (-(kappa ^ 2 / τ * -(kappa / τ * (β / τ) * (kappa ^ 2 / τ)))))) h4.1
    linarith
  bound_f' s hs := by
    have h1 := Classical.choose_spec (lin_exp_decay hτ 3)
    have h2 := Classical.choose_spec (lin_exp_decay hτ 4)
    have h3 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 3)
    have h4 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 4)
    refine (h2.2 _ _ s hs).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have := mul_nonneg (add_nonneg (abs_nonneg α) (abs_nonneg β)) h1.1
    have := mul_nonneg (add_nonneg (abs_nonneg (kappa / τ * (α + β / τ)))
      (abs_nonneg (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))))) h3.1
    have := mul_nonneg (add_nonneg (abs_nonneg (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) -
      kappa ^ 2 / τ * (kappa / τ * (α + β / τ))))
      (abs_nonneg (-(kappa ^ 2 / τ * -(kappa / τ * (β / τ) * (kappa ^ 2 / τ)))))) h4.1
    linarith
  bound_g s hs := by
    have h1 := Classical.choose_spec (lin_exp_decay hτ 3)
    have h2 := Classical.choose_spec (lin_exp_decay hτ 4)
    have h3 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 3)
    have h4 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 4)
    refine (h3.2 _ _ s hs).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have := mul_nonneg (add_nonneg (abs_nonneg α) (abs_nonneg β)) h1.1
    have := mul_nonneg (add_nonneg (abs_nonneg (β - τ * α)) (abs_nonneg (-(τ * β)))) h2.1
    have := mul_nonneg (add_nonneg (abs_nonneg (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ)) -
      kappa ^ 2 / τ * (kappa / τ * (α + β / τ))))
      (abs_nonneg (-(kappa ^ 2 / τ * -(kappa / τ * (β / τ) * (kappa ^ 2 / τ)))))) h4.1
    linarith
  bound_g' s hs := by
    have h1 := Classical.choose_spec (lin_exp_decay hτ 3)
    have h2 := Classical.choose_spec (lin_exp_decay hτ 4)
    have h3 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 3)
    have h4 := Classical.choose_spec (lin_exp_decay (div_pos (pow_pos kappa_pos 2) hτ) 4)
    refine (h4.2 _ _ s hs.le).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have := mul_nonneg (add_nonneg (abs_nonneg α) (abs_nonneg β)) h1.1
    have := mul_nonneg (add_nonneg (abs_nonneg (β - τ * α)) (abs_nonneg (-(τ * β)))) h2.1
    have := mul_nonneg (add_nonneg (abs_nonneg (kappa / τ * (α + β / τ)))
      (abs_nonneg (-(kappa / τ * (β / τ) * (kappa ^ 2 / τ))))) h3.1
    linarith
  fourier := ef_fourier α β hτ

end expPair

end LJ
