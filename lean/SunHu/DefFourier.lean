import SunHu.DefKernel
import LJLocal.Excess
import LJLocal.GenPer

/-! Derive finite Gram positivity for a radial kernel having the
properties in [SH]. We use the weighted character identity in
LJLocal.Excess. No numerical certificate is used. -/
open Real MeasureTheory Filter Topology Finset LJ
open scoped FourierTransform
noncomputable section
namespace SunHu.Defect.Kernel

variable {H : Plane → ℝ}

theorem invert (p : IsPosDefRadial H) (x : Plane) :
    (H x : ℂ) = ∫ ξ : Plane,
      Complex.exp (2*π*Complex.I*(Inner.inner ℝ x ξ : ℝ)) *
        𝓕 (fun z => (H z:ℂ)) ξ := by
  have c : Continuous (fun z => (H z:ℂ)) := Complex.continuous_ofReal.comp p.continuous
  have a := congrFun (c.fourierInv_fourier_eq p.integrable.ofReal p.integrable_fourier) x
  rw [←a, Real.fourierInv_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_comm]
  push_cast
  ring

theorem finite_gram (h : IsPosDefRadial H) {n : ℕ} (x : Fin n → Plane) (w : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j*H (x j-x i) := by
  let F := fun y : Plane => (H y:ℂ)
  let c := fun i j (ξ : Plane) =>
    ((w i*w j:ℝ):ℂ) * Complex.exp (2*π*Complex.I*(Inner.inner ℝ (x j-x i) ξ : ℝ))
  let q := fun i j ξ => c i j ξ * 𝓕 F ξ
  have k (i j) : Integrable (q i j) := by
    apply h.integrable_fourier.bdd_mul (f:=c i j) (c:=‖((w i*w j:ℝ):ℂ)‖)
    · unfold c; fun_prop
    · apply ae_of_all
      intro ξ
      unfold c
      rw [norm_mul,Complex.norm_exp]
      simp [Complex.mul_re,Complex.mul_im]
  have e (i j) : ∫ ξ, q i j ξ = ((w i*w j*H (x j-x i):ℝ):ℂ) := by
    simp only [q,c,mul_assoc ((w i*w j:ℝ):ℂ)]
    rw [integral_const_mul,Complex.ofReal_mul (w i*w j),invert h]
  have a : 0 ≤ ∫ ξ, (∑ i, ∑ j, q i j ξ).re := by
    apply integral_nonneg
    intro ξ
    obtain ⟨r,m,b⟩ := h.fourier_nonneg ξ
    unfold q c F
    simp only [b,←sum_mul,Local.sum_exp_weighted,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg (Complex.normSq_nonneg _) m
  have v (i) : Integrable (fun ξ => ∑ j, q i j ξ) :=
    integrable_finsetSum _ (fun j _ => k i j)
  have u := integral_re (integrable_finsetSum univ (fun i _ => v i))
  rw [integral_finsetSum univ (fun i _ => v i)] at u
  simp only [integral_finsetSum univ (fun j _ => k _ j),e,
    RCLike.re_to_complex,Complex.re_sum,Complex.ofReal_re] at u
  simp only [Complex.re_sum] at a
  exact a.trans u.le

theorem radial_psd (h : IsPosDefRadial H) : PSD (fun x y => H (x-y)) := by
  intro ι _ x w
  let e := (Fintype.equivFin ι).symm
  have a := finite_gram h (x ∘ e) (w ∘ e)
  simp only [Function.comp_apply,mul_assoc] at a
  unfold pair field
  simp_rw [mul_sum]
  rw [←e.sum_comp (fun i => ∑ j, w i * (w j * H (x j-x i)))]
  simp_rw [←e.sum_comp (fun j => w _ * (w j * H (x j-x _)))]
  exact a

end SunHu.Defect.Kernel
