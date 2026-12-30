import LJLow.CrLimit
import LJLow.TreesUpper

/-!
# Section 11.2. Fourier estimates for the actual convolution kernel

Use the normalized two-dimensional torus and orthogonality from Section
13. The coordinates of the torus are the phases on the lattice generators.
-/

open MeasureTheory Set
namespace LJ.Low
open LJ LowStatement

private lemma int_ch_real (x : Site) : Integrable (fun q => (chS x q).re) μ₂ := by
  refine (integrable_const (1 : ℝ)).mono'
    (Complex.continuous_re.comp (continuous_chS x)).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_chS x q).le

noncomputable def trigPoly (B : Finset Site) (a : Site → ℝ) (q : ℝ × ℝ) : ℂ :=
  ∑ x ∈ B, (a x : ℂ) * chS x q

lemma trigPoly_expansion (B : Finset Site) (a : Site → ℝ) (q : ℝ × ℝ) :
    ‖trigPoly B a q‖ ^ 2 = ∑ x ∈ B, ∑ y ∈ B, a x * a y * (chS (x - y) q).re := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  unfold trigPoly
  rw [map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_chS, sub_eq_add_neg, chS_add,
    mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma trigPoly_sq_int (B : Finset Site) (a : Site → ℝ) :
    Integrable (fun q => ‖trigPoly B a q‖ ^ 2) μ₂ := by
  simp_rw [trigPoly_expansion]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (int_ch_real (x - y)).const_mul _

lemma trigPoly_parseval (B : Finset Site) (a : Site → ℝ) :
    ∫ q, ‖trigPoly B a q‖ ^ 2 ∂μ₂ = ∑ x ∈ B, a x ^ 2 := by
  simp_rw [trigPoly_expansion]
  have hi (x y : Site) := (int_ch_real (x - y)).const_mul (a x * a y)
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  simp only [integral_const_mul, integral_re_chS, sub_eq_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hx, ite_true, pow_two]

lemma trigPoly_mean {B : Finset Site} (h0 : (0 : Site) ∈ B) (a : Site → ℝ) :
    ∫ q, (trigPoly B a q).re ∂μ₂ = a 0 := by
  simp only [trigPoly, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [integral_finsetSum _ fun x _ => (int_ch_real x).const_mul (a x)]
  simp only [integral_const_mul, integral_re_chS, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', h0, ite_true]

/-- The normalized squared modulus of the average over B. -/
noncomputable def meanSymbol (B : Finset Site) (q : ℝ × ℝ) : ℝ :=
  ((B.card : ℝ) ^ 2)⁻¹ * ‖trigPoly B (fun _ => 1) q‖ ^ 2

lemma meanSymbol_range (B : Finset Site) (q : ℝ × ℝ) : meanSymbol B q ∈ Icc (0 : ℝ) 1 := by
  unfold meanSymbol
  refine ⟨by positivity, ?_⟩
  have h : ‖trigPoly B (fun _ => 1) q‖ ≤ (B.card : ℝ) := by
    unfold trigPoly
    refine (norm_sum_le _ _).trans ?_
    simp
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)).trans
    inv_mul_le_one

lemma meanSymbol_mean {B : Finset Site} (hB : B.Nonempty) :
    ∫ q, meanSymbol B q ∂μ₂ = 1 / (B.card : ℝ) := by
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  unfold meanSymbol
  rw [integral_const_mul, trigPoly_parseval]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp

private noncomputable def latticeChar (q : ℝ × ℝ) : Multiplicative Site →* ℂ where
  toFun x := chS x.toAdd q
  map_one' := chS_zero q
  map_mul' x y := chS_add x.toAdd y.toAdd q

private noncomputable def feval (q : ℝ × ℝ) := AddMonoidAlgebra.lift ℝ ℂ Site (latticeChar q)

private lemma feval_mean (B : Finset Site) (q : ℝ × ℝ) : feval q (meanSq B) = (meanSymbol B q : ℂ) := by
  unfold feval meanSq meanSymbol trigPoly
  rw [Complex.sq_norm, Complex.ofReal_mul, ← Complex.mul_conj, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [AddMonoidAlgebra.lift_single, Complex.real_smul]
  simp only [Complex.ofReal_one, one_mul, conj_chS, sub_eq_add_neg]
  exact congrArg _ (chS_add x (-y) q)

lemma feval_support (P : Finset Site) (f : AddMonoidAlgebra ℝ Site) (h : ∀ v, f.coeff v ≠ 0 → v ∈ P)
    (q : ℝ × ℝ) : trigPoly P f.coeff q = feval q f := by
  unfold trigPoly feval
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum_of_support_subset f.coeff
    (show f.coeff.support ⊆ P from fun v hv => h v (Finsupp.mem_support_iff.mp hv)) _ (by simp)]
  exact Finset.sum_congr rfl fun v _ => Complex.real_smul.symm

lemma kernel_symbol {P B : Finset Site} (h : ∀ v, fieldKer B v ≠ 0 → v ∈ P) (q : ℝ × ℝ) :
    trigPoly P (fieldKer B) q = (((1 - meanSymbol B q) ^ 40 : ℝ) : ℂ) := by
  unfold fieldKer at *
  generalize (40 : ℕ) = j at *
  rw [feval_support _ _ h, map_pow, map_sub, map_one, feval_mean]
  push_cast
  rfl

lemma kernel_symbol_mem (B : Finset Site) (q : ℝ × ℝ) : (1 - meanSymbol B q) ^ 40 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := meanSymbol_range B q
  exact ⟨pow_nonneg (sub_nonneg.mpr h2) _, pow_le_one₀ (sub_nonneg.mpr h2) (by linarith)⟩

lemma fieldKer_diag {P B : Finset Site} (hB : B.Nonempty) (h0 : (0 : Site) ∈ P)
    (h : ∀ v, fieldKer B v ≠ 0 → v ∈ P) :
    1 - 40 / (B.card : ℝ) ≤ fieldKer B 0 := by
  have hm : Integrable (meanSymbol B) μ₂ := (trigPoly_sq_int B _).const_mul _
  have hp : Integrable (fun q => (trigPoly P (fieldKer B) q).re) μ₂ := by
    simp only [trigPoly, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact integrable_finsetSum _ fun v _ => (int_ch_real v).const_mul _
  have hh := integral_mono ((integrable_const (1 : ℝ)).sub (hm.const_mul 40)) hp (fun q => by
    simp only [Pi.sub_apply, kernel_symbol h, Complex.ofReal_re]
    have hh := one_add_mul_le_pow (show -2 ≤ -meanSymbol B q by linarith [(meanSymbol_range B q).2]) 40
    norm_num only [Nat.cast_ofNat] at hh
    rw [← sub_eq_add_neg] at hh
    linarith)
  rw [trigPoly_mean h0] at hh
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_const _) (hm.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, meanSymbol_mean hB] at hh
  simpa only [one_div, div_eq_mul_inv, one_mul] using hh

lemma fieldKer_sq {P B : Finset Site} (h : ∀ v, fieldKer B v ≠ 0 → v ∈ P) :
    ∑ v ∈ P, fieldKer B v ^ 2 ≤ 1 := by
  rw [← trigPoly_parseval]
  have he := integral_mono (trigPoly_sq_int P (fieldKer B)) (integrable_const (1 : ℝ)) (fun q => by
    rw [kernel_symbol h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_symbol_mem B q).1]
    exact pow_le_one₀ (kernel_symbol_mem B q).1 (kernel_symbol_mem B q).2)
  simpa using he

end LJ.Low
