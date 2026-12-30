import SunHu.Pressure

/-! Algebra of the pure-power minorant in Lemma 4.1. The Fourier
inequality and the periodic ground-state bound enter separately. -/
open LJ Real MeasureTheory
noncomputable section
namespace SunHu.Powers
variable (p : Powers)

def ct (t : ℝ) := p.n*p.a^(-p.m)/(p.m-p.n)*(t^(p.m/p.n)-t)
def k₀ := p.m/2*Gen.Z p.m

theorem split_potential {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z) :
    p.potential (p.ell t*z) = t*p.potential (p.a*z) + p.ct t*z^(-p.m) := by
  have a := p.a_pos
  have n := p.n_pos
  have e : (t ^ (-p.n⁻¹)) ^ (-p.m) = t ^ (p.m/p.n) := by
    rw [←Real.rpow_mul ht.le]; ring_nf
  have f : (t ^ (-p.n⁻¹)) ^ (-p.n) = t := by
    rw [←Real.rpow_mul ht.le,neg_mul_neg,inv_mul_cancel₀ n.ne',rpow_one]
  unfold potential Gen.V ell ct
  simp only [Real.mul_rpow (by positivity : 0 ≤ p.a * t ^ (-p.n⁻¹)) hz,
    Real.mul_rpow a.le hz,Real.mul_rpow a.le (rpow_pos_of_pos ht (-p.n⁻¹)).le,e,f]
  ring

theorem ct_pos {t : ℝ} (ht : 1 < t) : 0 < p.ct t := by
  have h : t < t^(p.m/p.n) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt ht p.rho
  exact mul_pos (div_pos (mul_pos p.n_pos (rpow_pos_of_pos p.a_pos _)) p.gap)
    (sub_pos.mpr h)

theorem lattice_identity :
    p.a ^ (-p.m)*Gen.Z p.m = p.a ^ (-p.n)*Gen.Z p.n := by
  have a := p.a_pos
  have e : p.a ^ (p.m-p.n) = Gen.Z p.m/Gen.Z p.n :=
    Gen.spacing_rpow p.n_gt p.hm
  have h : p.a ^ (-p.n) = p.a ^ (-p.m)*p.a ^ (p.m-p.n) := by
    rw [←rpow_add a];ring_nf
  rw [h,e]
  have := Gen.Zn_pos p.n_gt
  field_simp

theorem ct_mass (t : ℝ) :
    p.ct t * Gen.Z p.m = 2*|p.e| *p.n/(p.m-p.n)*(t^(p.m/p.n)-t) := by
  rw [abs_of_neg p.e_neg,p.e_formula]
  unfold ct
  linear_combination (p.n/(p.m-p.n)*(t^(p.m/p.n)-t)) * p.lattice_identity

theorem base_energy (t : ℝ) : p.lat t = t*p.e + p.ct t*Gen.Z p.m/2 := by
  rw [p.ct_mass,lat,abs_of_neg p.e_neg]
  have := p.gap
  field_simp
  ring

theorem pressure_coefficient {t : ℝ} (ht : 0 < t) : p.ct t*p.k₀ = 2*p.g t := by
  rw [k₀,mul_left_comm,p.ct_mass,g,slope]
  have e : t^(p.m/p.n-1)*t = t^(p.m/p.n) := by
    rw [←Real.rpow_add_one ht.ne',sub_add_cancel]
  linear_combination -(p.n*|p.e| *p.m/(p.m-p.n))*e

/-- M is the number of lattice sites in the reference period here.
The inequality contains the nonzero Fourier modes as F. -/
theorem minorant {t N M E base pure F : ℝ} (ht : 1 < t) (hm : 0 < M)
    (split : E = t*base + p.ct t*pure)
    (ground : p.e*N ≤ base)
    (fourier : F + p.k₀*N^2/M - (p.k₀-Gen.Z p.m)*N ≤ 2*pure) :
    p.ct t/2*(F + p.k₀*(N-M)^2/M) ≤ E - p.chem t*N + p.g t*M := by
  have tp := zero_lt_one.trans ht
  have h := p.pressure_coefficient tp
  have e : p.k₀*(N-M)^2/M = p.k₀*N^2/M - 2*p.k₀*N + p.k₀*M := by field_simp; ring
  rw [e,chem,p.base_energy,split]
  linarith [mul_le_mul_of_nonneg_left ground tp.le,
    mul_le_mul_of_nonneg_left fourier (p.ct_pos ht).le,congrArg (·*N) h,congrArg (·*M) h]




open Filter Topology

theorem pressure_by_spacing {t : ℝ} (ht : 0 < t) :
    p.g t = -p.ell t/2 * deriv (Gen.latEnergy p.m p.n) (p.ell t) := by
  have a := p.a_pos
  have n := p.n_pos
  have l := p.ell_pos ht
  have diff : DifferentiableAt ℝ (Gen.latEnergy p.m p.n) (p.ell t) := by
    have x : DifferentiableAt ℝ (fun r => r/p.a) (p.ell t) :=
      differentiableAt_id.div_const _
    have m := x.rpow_const (p := -p.m) (.inl (div_pos l a).ne')
    have k := x.rpow_const (p := -p.n) (.inl (div_pos l a).ne')
    have e : DifferentiableAt ℝ (fun r => 1/2 * (p.a^(-p.n)*Gen.Z p.n) *
        Gen.V p.m p.n (r/p.a)) (p.ell t) :=
      (differentiableAt_const _).mul ((((differentiableAt_const _).mul m).sub
        ((differentiableAt_const _).mul k)).div_const _)
    apply e.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds l] with y hy using Gen.latEnergy_eq p.n_gt p.hm hy
  have d : HasDerivAt p.ell (-(p.ell t)/(p.n*t)) t := by
    apply ((hasDerivAt_rpow_const (x:=t) (p:= -p.n⁻¹) (.inl ht.ne')).const_mul p.a).congr_deriv
    rw [Real.rpow_sub ht,Real.rpow_one,ell]
    field_simp
  have d' := (diff.hasDerivAt.comp t d).congr_of_eventuallyEq (f₁:=p.lat) (by
    filter_upwards [lt_mem_nhds ht] with x hx using (p.lat_eq hx).symm)
  have eq := (p.lat_deriv ht).unique d'
  rw [g,eq]
  field_simp

end SunHu.Powers

