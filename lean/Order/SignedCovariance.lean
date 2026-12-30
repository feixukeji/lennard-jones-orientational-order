import Order.PixelBasis

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned

variable {d n : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ] {B H t : ℝ}

lemma covariance_young {f g : Vec d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (zero : (∫ x, g x ∂μ) = 0) (ht : 0 < t) :
    |∫ x, f x*g x ∂μ| ≤ t*varianceCost μ f + (∫ x, g x^2 ∂μ)/t := by
  let m := ∫ x, f x ∂μ
  let F (x : Vec d) := f x - m
  have hF : MemLp F 2 μ := hf.sub (memLp_const m)
  have center : (∫ x, F x*g x ∂μ) = ∫ x, f x*g x ∂μ := by
    have prod : Integrable (fun x => f x*g x) μ := hf.integrable_mul hg
    simp only [F,sub_mul]
    rw [integral_sub prod ((hg.integrable (by norm_num)).const_mul m),
      integral_const_mul,zero,mul_zero,sub_zero]
  have young (a b : ℝ) : |a*b| ≤ t*a^2+b^2/t := by
    have sq := sq_nonneg (t*|a| - |b|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at sq
    rw [abs_mul]
    apply le_of_mul_le_mul_right _ ht
    rw [add_mul,div_mul_cancel₀ _ ht.ne']
    linarith only [sq,sq_nonneg (t*a),sq_nonneg b]
  rw [← center]
  calc
    _ ≤ ∫ x, |F x*g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, t*F x^2 + g x^2/t ∂μ :=
      integral_mono (hF.integrable_mul hg).abs
        ((hF.integrable_sq.const_mul t).add (hg.integrable_sq.div_const t)) (fun x => young _ _)
    _ = _ := by
      rw [integral_add (hF.integrable_sq.const_mul t) (hg.integrable_sq.div_const t),
        integral_const_mul,integral_div,varianceCost]

theorem signed_covariance (f g : Fin n → Vec d → ℝ) (ht : 0 < t)
    (force : ∀ σ : Signs n, let F := fun x => signDot σ (fun i => f i x)
      MemLp F 2 μ ∧ varianceCost μ F ≤ B)
    (field : ∀ i, MemLp (g i) 2 μ ∧ (∫ x, g i x ∂μ) = 0 ∧ (∫ x, (g i x)^2 ∂μ) ≤ H) :
    Integrable (fun x => ∑ i, f i x*g i x) μ ∧
      |∫ x, ∑ i, f i x*g i x ∂μ| ≤ t*B + n*H/t := by
  let N := (Fintype.card (Signs n):ℝ)
  have np : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let F (σ : Signs n) (x : Vec d) := signDot σ (fun i => f i x)
  let G (σ : Signs n) (x : Vec d) := signDot σ (fun i => g i x)
  have hG (σ : Signs n) : MemLp (G σ) 2 μ := by
    unfold G signDot
    exact memLp_finsetSum univ fun i _ => (field i).1.const_mul (signValue σ i)
  have zero (σ : Signs n) : (∫ x, G σ x ∂μ) = 0 := by
    unfold G signDot
    rw [integral_finsetSum univ (fun i _ =>
      ((field i).1.integrable (by norm_num)).const_mul (signValue σ i))]
    exact sum_eq_zero fun i _ => by rw [integral_const_mul,(field i).2.1,mul_zero]
  have prod (σ : Signs n) : Integrable (fun x => F σ x*G σ x) μ :=
    (force σ).1.integrable_mul (hG σ)
  have cross (x : Vec d) : ∑ σ, F σ x*G σ x = N*∑ i, f i x*g i x :=
    sign_cross (fun i => f i x) (fun i => g i x)
  constructor
  · have total := integrable_finsetSum univ (fun σ _ => prod σ)
    simp_rw [cross] at total
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr np.ne') _).mp total
  have mass : (∑ σ, ∫ x, G σ x^2 ∂μ) ≤ N*(n*H) := by
    have second (x : Vec d) : ∑ σ, G σ x^2 = N*∑ i, g i x^2 :=
      sign_second (fun i => g i x)
    rw [← integral_finsetSum univ (fun σ _ => (hG σ).integrable_sq)]
    simp_rw [second]
    rw [integral_const_mul,integral_finsetSum univ (fun i _ => (field i).1.integrable_sq)]
    refine mul_le_mul_of_nonneg_left ?_ np.le
    refine (sum_le_sum (s := univ) (fun i _ => (field i).2.2)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have each (σ : Signs n) : |∫ x, F σ x*G σ x ∂μ| ≤ t*B + (∫ x, G σ x^2 ∂μ)/t :=
    (covariance_young (force σ).1 (hG σ) (zero σ) ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left (force σ).2 ht.le) le_rfl)
  have total : N*|∫ x, ∑ i, f i x*g i x ∂μ| = |∑ σ, ∫ x, F σ x*G σ x ∂μ| := by
    rw [← integral_finsetSum univ (fun σ _ => prod σ)]
    simp_rw [cross]
    rw [integral_const_mul,abs_mul,abs_of_pos np]
  apply le_of_mul_le_mul_left _ np
  rw [total]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun σ _ => each σ).trans ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right mass ht.le)).trans_eq ?_
  unfold N
  ring

end Orient.Vib.Pinned
