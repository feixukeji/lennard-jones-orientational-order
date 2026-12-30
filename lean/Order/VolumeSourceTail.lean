import Order.VolumeSourceDefs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A rescaled integrable majorant for the Euclidean sixth-power tail.
Folding an inner ball and subtracting its mass gives the same tail
estimate on the torus, without choosing nearest representatives. -/
noncomputable section
open LJ LJ.Exp Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Source
open Thin

def mass := ∫ u, kd 6 u
def tailCost := 3^6 * mass
def kernel (x u : Plane) := kd 6 (x-u)
def tail (x : Plane) (b : ℝ) (u : Plane) := 3^6 / b^6 * kd 6 (b⁻¹ • (x-u))

lemma mass_nn : 0 ≤ mass := integral_nonneg fun _ => (kd_pos ..).le
lemma tailCost_nn : 0 ≤ tailCost := mul_nonneg (by norm_num) mass_nn

private lemma kd_int : Integrable (kd 6) volume :=
  integrable_one_add_norm (by simpa [Plane] using (by norm_num : (2:ℝ) < 6))

lemma kernel_int (x : Plane) : Integrable (kernel x) volume :=
  (volume.measurePreserving_sub_left x).integrable_comp_of_integrable kd_int

lemma kernel_mass (x : Plane) : (∫ u, kernel x u) = mass :=
  integral_sub_left_eq_self (kd 6) volume x

lemma kernel_nn (x u : Plane) : 0 ≤ kernel x u := (kd_pos ..).le

variable {b : ℝ} {x u : Plane}

lemma tail_nn (x : Plane) (b : ℝ) (u : Plane) : 0 ≤ tail x b u :=
  mul_nonneg (by positivity) (kd_pos ..).le

lemma tail_int (x : Plane) (hb : 0 < b) : Integrable (tail x b) volume := by
  have h := (integrable_comp_smul_iff volume (kd 6) (inv_ne_zero hb.ne')).mpr kd_int
  exact ((volume.measurePreserving_sub_left x).integrable_comp_of_integrable h).const_mul _

lemma tail_mass (x : Plane) (hb : 0 < b) :
    (∫ u, tail x b u) = tailCost / b^4 := by
  unfold tail tailCost mass
  rw [integral_const_mul, integral_sub_left_eq_self (fun y : Plane => kd 6 (b⁻¹ • y)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume (kd 6) hb.le,
    show Module.finrank ℝ Plane = 2 by simp [Plane], smul_eq_mul]
  field_simp

lemma tail_le (hb : 0 < b) (far : b ≤ 2*(1+‖x-u‖)) : kernel x u ≤ tail x b u := by
  have e : 1+‖b⁻¹ • (x-u)‖ ≤ 3/b * (1+‖x-u‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), ← div_eq_inv_mul,
      div_mul_eq_mul_div, le_div_iff₀ hb, add_mul, div_mul_cancel₀ _ hb.ne']
    linarith
  unfold kernel tail
  rw [← div_pow, ← Real.rpow_ofNat]
  exact kd_le_of (by norm_num) (by positivity) e

lemma folded (p : Period) {A : Set Plane} (ma : MeasurableSet A) (sm : p.SmallWindow A)
    {f : Plane → ℝ} (hf : IntegrableOn f p.domain) :
    IntegrableOn (fun u => f (p.fold u)) A ∧
      (∫ z in p.fold '' A, f z) = ∫ u in A, f (p.fold u) := by
  have mp := p.preserving ma sm
  have hi := hf.mono_set (show p.fold '' A ⊆ p.domain by rintro _ ⟨u, _, rfl⟩; exact p.fold_mem u)
  refine ⟨mp.integrable_comp_of_integrable hi, ?_⟩
  have m := hi.aestronglyMeasurable
  rw [← mp.map_eq] at m ⊢
  exact integral_map mp.measurable.aemeasurable m

lemma periodic_tail {p : Period} (hp : 4 < p.L) {A : Set Plane}
    (ma : MeasurableSet A) (sm : p.SmallWindow A) (x : Plane) (hb : 0 < b)
    (far : ∀ u ∉ A, b ≤ 2*(1+‖x-u‖)) :
    (∫ z in p.domain \ (p.fold '' A), K6 p x z) ≤ tailCost / b^4 := by
  obtain ⟨test, total⟩ := K6_integral hp x
  have sub : p.fold '' A ⊆ p.domain := by rintro _ ⟨u, _, rfl⟩; exact p.fold_mem u
  obtain ⟨hi, eq⟩ := folded p ma sm test.int
  have inner : (∫ u in A, kernel x u) ≤ ∫ u in A, K6 p x (p.fold u) := by
    refine integral_mono (kernel_int x).integrableOn hi fun u => ?_
    change kernel x u ≤ K6 p x (p.fold u)
    rw [kernel, kd_six, K6, d_symm, d_fold, d_symm]
    exact inv_anti₀ (by have := d_nonneg p x u; positivity)
      (pow_le_pow_left₀ (by have := d_nonneg p x u; positivity)
        (add_le_add_right (by simpa using d_le p x u 0) 1) _)
  have outside : (∫ u in Aᶜ, kernel x u) ≤ tailCost / b^4 := by
    rw [← tail_mass x hb]
    refine (setIntegral_mono_on (kernel_int x).integrableOn (tail_int x hb).integrableOn
      ma.compl (fun u hu => tail_le hb (far u hu))).trans ?_
    exact setIntegral_le_integral (tail_int x hb) (.of_forall (tail_nn x b))
  rw [setIntegral_sdiff (p.measurable_image ma) test.int sub, eq]
  have sum := (integral_add_compl ma (kernel_int x)).trans (kernel_mass x)
  change (∫ z in p.domain, K6 p x z) ≤ mass at total
  linarith only [total, inner, sum, outside]

end Orient.Evo.Volume.Source
