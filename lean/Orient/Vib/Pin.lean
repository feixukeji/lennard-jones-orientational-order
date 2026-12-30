import Orient.Vib.Translation
import Orient.Vib.Branch

/-! Reflection exchanging the pin and the full mean, up to sign.
Its square is the identity, so its Jacobian has absolute value one. -/
noncomputable section
open LJ MeasureTheory Finset
open scoped ENNReal
namespace Orient.Vib

lemma lintegral_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E →ₗ[ℝ] E)
    (h : Function.Involutive A) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∫⁻ x, f (A x) ∂μ := by
  have d : |LinearMap.det A| = 1 := by
    apply (pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero).mp
    have e : A.comp A = LinearMap.id := LinearMap.ext h
    rw [sq_abs,pow_two,← LinearMap.det_comp,e,LinearMap.det_id,one_pow]
  let T := (LinearEquiv.ofInvolutive A h).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  apply MeasurePreserving.lintegral_map_equiv f T
  refine ⟨T.measurable,?_⟩
  ext S hs
  rw [Measure.map_apply T.measurable hs]
  have e : T ⁻¹' S = A '' S := by
    ext x
    exact ⟨fun u => ⟨A x,u,h _⟩,by rintro ⟨y,hy,rfl⟩; change A (A y) ∈ S; rwa [h y]⟩
  rw [e,Measure.addHaar_image_linearMap,d,ENNReal.ofReal_one,one_mul]

variable {M : ℕ}
abbrev Sites (M : ℕ) := Fin M × Fin M

def mean (P : Finset (Sites M)) : Field M →ₗ[ℝ] Plane where
  toFun u := (P.card:ℝ)⁻¹ • ∑ i ∈ P, u i
  map_add' := by intros; simp [sum_add_distrib,smul_add]
  map_smul' := by
    intro a u
    simp only [Pi.smul_apply,RingHom.id_apply,← Finset.smul_sum]
    rw [smul_comm]

lemma mean_shift {P : Finset (Sites M)} (hp : P.Nonempty) (u : Field M) (d : Plane) :
    mean P (shift u d) = mean P u+d := by
  have a : (P.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,shift,sum_add_distrib,sum_const,smul_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ a]

def reflect (P : Finset (Sites M)) : Field M →ₗ[ℝ] Field M where
  toFun u := shift u (-(mean P u + mean univ u))
  map_add' := by
    intro u v
    ext1 i
    simp only [shift,Pi.add_apply,map_add]
    abel
  map_smul' := by
    intro a u
    ext1 i
    simp only [shift,Pi.smul_apply,map_smul,RingHom.id_apply,smul_add,smul_neg]

lemma reflected_mean {P : Finset (Sites M)} (hp : P.Nonempty) (u : Field M) :
    mean P (reflect P u) = -mean univ u := by
  change mean P (shift u _) = _
  rw [mean_shift hp]; abel

lemma reflect_twice {P : Finset (Sites M)} (hp : P.Nonempty) :
    Function.Involutive (reflect P) := by
  intro u
  have hu : (univ : Finset (Sites M)).Nonempty := hp.mono (subset_univ _)
  have h : mean univ (reflect P u) = -mean P u := by
    change mean univ (shift u _) = _
    rw [mean_shift hu]; abel
  change shift (reflect P u) (-(mean P (reflect P u)+mean univ (reflect P u))) = u
  rw [reflected_mean hp,h]
  ext1 i
  simp only [shift,reflect,LinearMap.coe_mk,AddHom.coe_mk]
  abel

lemma mean_bound (h : 0 < M) (u : Field M) :
    ‖mean univ u‖^2 / 2 ≤ (∑ i, ‖u i‖^2) / (2*(M:ℝ)^2) := by
  have p : (0:ℝ) < M := by exact_mod_cast h
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : Sites M => (1:ℝ)) (fun i => ‖u i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,mul_one] at a
  have b := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ u) 2).trans a
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,norm_smul,Real.norm_eq_abs,card_univ,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,abs_of_nonneg (by positivity :
    0 ≤ ((M:ℝ)*M)⁻¹)]
  field_simp
  linarith

theorem pin_nonempty {R : ℕ} (h : 0 < R) : (pinSet R (100*R)).Nonempty := by
  let i : Sites (100*R) := (⟨70*R,by omega⟩,⟨50*R,by omega⟩)
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simp only [i,rad]
  omega

def pinned (K : Field M → ℝ≥0∞) (P : Finset (Sites M)) (c : ℝ) (u : Field M) :=
  if K u = ⊤ then (0:ℝ≥0∞) else ENNReal.ofReal (Real.exp (c-(K u).toReal-‖mean P u‖^2/2))

lemma pin_integral (K : Field M → ℝ≥0∞) (hK : ∀ u d, K (shift u d) = K u)
    {P : Finset (Sites M)} (hp : P.Nonempty) (c : ℝ) :
    ENNReal.ofReal (Real.exp c * ∫ u, density K u) ≤ ∫⁻ u, pinned K P c u := by
  have h : 0 < M := by obtain ⟨i,_⟩ := hp; exact (Nat.zero_le _).trans_lt i.1.isLt
  by_cases hi : Integrable (density K)
  · have nn : 0 ≤ᵐ[volume] density K := by
      refine Filter.Eventually.of_forall fun u => ?_
      change 0 ≤ density K u
      unfold density; split <;> positivity
    rw [lintegral_reflect volume (reflect P) (reflect_twice hp),ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hi nn,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro u
    have a : K (reflect P u) = K u := hK _ _
    simp only [pinned,density,a,reflected_mean hp,norm_neg]
    split
    · simp
    rw [← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [mean_bound h u]))
  simp [integral_undef hi]

end Orient.Vib
