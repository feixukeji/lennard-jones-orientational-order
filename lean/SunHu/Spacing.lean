import LJLocal.GenSpacing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Sun–Hu §1.1. The parameter t is determined by the chemical potential. -/
open LJ Set Filter Topology
noncomputable section
namespace SunHu

structure Powers where
  m : ℝ
  n : ℝ
  hn : 6 ≤ n
  hm : n < m

namespace Powers

variable (p : Powers)
def potential (r : ℝ) := Gen.V p.m p.n r
def a := Gen.spacing p.m p.n
def e := Gen.e p.m p.n
def ell (t : ℝ) := p.a * t ^ (-(p.n)⁻¹)
def lat (t : ℝ) := |p.e| * (p.n * t ^ (p.m/p.n) - p.m*t) / (p.m-p.n)
def slope (t : ℝ) := |p.e| * p.m * (t ^ (p.m/p.n-1) - 1) / (p.m-p.n)
def g (t : ℝ) := p.n/2*t*p.slope t
def chem (t : ℝ) := p.lat t + p.g t

theorem n_gt : 2 < p.n := by linarith [p.hn]
theorem n_pos : 0 < p.n := by linarith [p.hn]
theorem m_pos : 0 < p.m := p.n_pos.trans p.hm
theorem gap : 0 < p.m - p.n := sub_pos.mpr p.hm
theorem rho : 1 < p.m/p.n := (one_lt_div p.n_pos).mpr p.hm
theorem a_pos : 0 < p.a := Gen.spacing_pos p.n_gt p.hm
theorem e_neg : p.e < 0 := (Gen.spacingFacts p.m p.n p.n_gt p.hm).2.2.2.2
theorem e_formula : p.e = -(1/2)*p.a ^ (-p.n)*Gen.Z p.n :=
  (Gen.spacingFacts p.m p.n p.n_gt p.hm).2.2.2.1
theorem ell_pos {t : ℝ} (ht : 0 < t) : 0 < p.ell t :=
  mul_pos p.a_pos (Real.rpow_pos_of_pos ht _)

theorem lat_eq {t : ℝ} (ht : 0 < t) : Gen.latEnergy p.m p.n (p.ell t) = p.lat t := by
  rw [Gen.latEnergy_eq p.n_gt p.hm (p.ell_pos ht), ell,a,mul_div_cancel_left₀ _ (Gen.spacing_pos p.n_gt p.hm).ne']
  have h₁ : (t ^ (-(p.n)⁻¹)) ^ (-p.m) = t ^ (p.m/p.n) := by
    rw [←Real.rpow_mul ht.le]; congr 1; ring
  have h₂ : (t ^ (-(p.n)⁻¹)) ^ (-p.n) = t := by
    rw [←Real.rpow_mul ht.le,neg_mul_neg,inv_mul_cancel₀ p.n_pos.ne',Real.rpow_one]
  rw [lat,abs_of_neg p.e_neg,p.e_formula,Gen.V,h₁,h₂,a]
  ring

theorem lat_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt p.lat (p.slope t) t := by
  have h := ((Real.hasDerivAt_rpow_const (x:=t) (p:=p.m/p.n) (Or.inl ht.ne')).const_mul p.n).sub
    ((hasDerivAt_id' t).const_mul p.m)
  convert ((h.const_mul |p.e|).div_const (p.m-p.n)) using 1
  · rfl
  unfold slope
  have := p.n_pos
  field_simp

theorem slope_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt p.slope (|p.e| * (p.m/p.n) * t ^ (p.m/p.n-2)) t := by
  have h := Real.hasDerivAt_rpow_const (x:=t) (p:=p.m/p.n-1) (Or.inl ht.ne')
  convert (((h.sub_const 1).const_mul (|p.e| * p.m)).div_const (p.m-p.n)) using 1
  · rfl
  rw [show p.m/p.n - 1 - 1 = p.m/p.n - 2 by ring]
  have := p.n_pos
  have := p.gap
  field_simp

theorem curvature {t : ℝ} (ht : 0 < t) : 0 < deriv p.slope t := by
  rw [(p.slope_deriv ht).deriv]
  apply mul_pos _ (Real.rpow_pos_of_pos ht _)
  exact mul_pos (abs_pos.mpr p.e_neg.ne) (div_pos p.m_pos p.n_pos)

theorem slope_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ p.slope t :=
  div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) p.m_pos.le)
    (sub_nonneg.mpr (Real.one_le_rpow ht (sub_nonneg.mpr p.rho.le)))) p.gap.le

theorem chem_one : p.chem 1 = p.e := by
  simp only [chem,lat,g,slope,Real.one_rpow,sub_self,mul_zero,zero_div,add_zero,
    mul_one,abs_of_neg p.e_neg]
  apply (div_eq_iff p.gap.ne').mpr
  ring

theorem slope_strict : StrictMonoOn p.slope (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (p.slope_deriv (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
  · exact fun x hx => p.curvature (zero_lt_one.trans_le (interior_subset hx))

theorem lat_mono : MonotoneOn p.lat (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x hx => (p.lat_deriv (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
  · exact fun x hx => (p.lat_deriv (zero_lt_one.trans_le (show 1 ≤ x from interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have h : 1 ≤ x := interior_subset hx
    rw [(p.lat_deriv (zero_lt_one.trans_le h)).deriv]
    exact p.slope_nonneg h

theorem chem_strict : StrictMonoOn p.chem (Ici 1) := by
  intro x hx y hy hxy
  have h : 0 < x := zero_lt_one.trans_le hx
  have u := p.n_pos
  exact add_lt_add_of_le_of_lt (p.lat_mono hx hy hxy.le)
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (mul_le_mul_of_nonneg_left hxy.le (by positivity))
      (p.slope_strict hx hy hxy) (p.slope_nonneg hx) (by have := h.trans hxy; positivity))

theorem chem_continuous : ContinuousOn p.chem (Ici 1) := by
  intro t ht
  have h := zero_lt_one.trans_le (show 1 ≤ t from ht)
  exact ((p.lat_deriv h).continuousAt.add
    (((continuousAt_const (y:=p.n/2)).mul (continuousAt_id' t)).mul (p.slope_deriv h).continuousAt)).continuousWithinAt

theorem chem_limit : Tendsto p.chem atTop atTop := by
  have h : 0 < p.slope 2 := by
    have a := p.slope_strict (show (1:ℝ) ∈ Ici 1 by simp) (show (2:ℝ) ∈ Ici 1 by simp) (by norm_num)
    exact (p.slope_nonneg le_rfl).trans_lt a
  have g : Tendsto (fun t : ℝ => p.lat 1 + p.n/2*t*p.slope 2) atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_id.const_mul_atTop
      (show 0 < p.n/2 by linarith [p.hn])).atTop_mul_const h)
  apply tendsto_atTop_mono' atTop _ g
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  have h1 : 1 ≤ t := by linarith
  apply add_le_add (p.lat_mono (show (1:ℝ) ∈ Ici 1 by simp) h1 h1)
  have := p.n_pos
  exact mul_le_mul_of_nonneg_left (p.slope_strict.monotoneOn (by simp) h1 ht) (by positivity)

theorem reference_unique {μ : ℝ} (hμ : p.e < μ) :
    ∃! t, 1 < t ∧ p.chem t = μ := by
  obtain ⟨t,ht,eq⟩ := intermediate_value_Ici p.chem_continuous p.chem_limit
    (show μ ∈ Ici (p.chem 1) by rw [p.chem_one]; exact hμ.le)
  have H : 1 < t := lt_of_le_of_ne ht (by intro e; rw [← e,p.chem_one] at eq; exact hμ.ne eq)
  exact ⟨t,⟨H,eq⟩,fun u hu => p.chem_strict.injOn hu.1.le ht (hu.2.trans eq.symm)⟩

def reference (μ : ℝ) := if h : p.e < μ then (p.reference_unique h).choose else 1
def spacing (μ : ℝ) := p.ell (p.reference μ)

theorem reference_spec {μ : ℝ} (hμ : p.e < μ) :
    1 < p.reference μ ∧ p.chem (p.reference μ) = μ := by
  unfold reference
  rw [dite_eq_left hμ]
  exact (p.reference_unique hμ).choose_spec.1

theorem spacing_pos (μ : ℝ) : 0 < p.spacing μ := by
  apply p.ell_pos
  unfold reference
  split
  next h => exact zero_lt_one.trans (p.reference_unique h).choose_spec.1.1
  next => exact zero_lt_one

end Powers
end SunHu

