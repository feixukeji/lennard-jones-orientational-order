import Orient.External

/-! Symmetric localization. The matrix estimate applies to wall Hessians.
For smooth interactions the bilinear form can be used directly, charging
each list to a coordinate of maximal displacement. Only the two marginal
majorants need to be measurable. -/
noncomputable section
open Finset
namespace Orient.Vib.Cpl

variable {n : ℕ}

def quadratic (M : Fin n → Fin n → ℝ) (z : Fin n → ℝ) :=
  ∑ i, ∑ h, M i h * z i * z h

def rows (M : Fin n → Fin n → ℝ) (ζ : Fin n → ℝ) (i : Fin n) :=
  ∑ h, |M i h| * (ζ i - ζ h)^2

private lemma pair_cut (q a b z w : ℝ) :
    2*(q*(a*z)*(b*w)) ≤ q*a^2*z*w + q*b^2*w*z +
      (|q| *(a-b)^2*z^2 + |q| *(b-a)^2*w^2) := by
  have h : 0 ≤ |q| *(z^2+w^2) + q*z*w := by
    rcases le_total 0 q with h|h
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg h (sq_nonneg (z+w)),mul_nonneg h (sq_nonneg (z-w))]
    rw [abs_of_nonpos h]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (z+w)),
      mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (z-w))]
  linarith only [mul_nonneg (sq_nonneg (a-b)) h]

lemma localize (M : Fin n → Fin n → ℝ) (ζ z : Fin n → ℝ)
    (sym : ∀ i h, M i h = M h i) :
    quadratic M (ζ*z) ≤
      (∑ i, ζ i ^ 2 * (z i * ∑ h, M i h * z h)) + ∑ i, rows M ζ i * z i ^ 2 := by
  let T := fun i h => M i h * ζ i ^ 2 * z i * z h + |M i h| *(ζ i-ζ h)^2*z i ^ 2
  have p : 2*quadratic M (ζ*z) ≤ ∑ i, ∑ h, (T i h + T h i) := by
    unfold quadratic
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro h _
    simp only [T,Pi.mul_apply,sym h i]
    linarith only [pair_cut (M i h) (ζ i) (ζ h) (z i) (z h)]
  simp_rw [sum_add_distrib] at p
  rw [sum_comm (f := fun i h => T h i)] at p
  refine (show quadratic M (ζ*z) ≤ ∑ i, ∑ h, T i h by linarith).trans_eq ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [rows,sum_mul,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun h _ => by unfold T; ring

def normSq (z : Fin n → ℝ) := ∑ i, z i ^ 2

private lemma young {b : ℝ} (hb : 0 < b) (ζ z R : Fin n → ℝ)
    (hζ : ∀ i, ζ i ^ 2 ≤ 1) :
    -(b*normSq (ζ*z) + normSq R/b) ≤ ∑ i, ζ i ^ 2 * (z i * R i) := by
  simp only [normSq,Pi.mul_apply,mul_sum,sum_div,← sum_add_distrib,← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  have a : -(b*(ζ i*z i)^2 + (ζ i*R i)^2/b) ≤ ζ i ^ 2 * (z i * R i) := by
    field_simp
    nlinarith only [sq_nonneg (b*ζ i*z i+ζ i*R i),sq_nonneg (b*ζ i*z i-ζ i*R i)]
  refine le_trans (neg_le_neg (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hb.le))) a
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (hζ i)

/-- Split the tested drift into its short, mass, and long parts.
`form` evaluates the common short Hessians on the localized direction.
`work` evaluates them on the discrepancy and the test direction. -/
structure Match (A m b s E P Q : ℝ) (ζ u g : Fin n → ℝ) where
  form : ℝ
  work : ℝ
  H : Fin n → ℝ
  R : Fin n → ℝ
  drift : A*(∑ i, ζ i ^ 2 * (u i*g i)) =
    work + A*m^2*normSq (ζ*u) + ∑ i, ζ i ^ 2 * (u i*R i)
  coercive : E + b * normSq (ζ*u) ≤ form + A*m^2*normSq (ζ*u)
  nonneg : ∀ i, 0 ≤ H i
  cutoff : form ≤ work + s*(∑ i, H i*u i^2)
  moment : ∑ i, H i ^ 26 ≤ P
  tail : normSq R / b ≤ Q

theorem Match.bound {A m b s E P Q : ℝ} {ζ u g : Fin n → ℝ}
    (d : Match A m b s E P Q ζ u g) (hb : 0 < b) (hζ : ∀ i, ζ i ^ 2 ≤ 1) :
    E ≤ A*(∑ i, ζ i ^ 2*(u i*g i)) + s*(∑ i, d.H i*u i ^ 2) + Q := by
  linarith only [d.drift,d.cutoff,d.coercive,young hb ζ u d.R hζ,d.tail]

end Orient.Vib.Cpl
