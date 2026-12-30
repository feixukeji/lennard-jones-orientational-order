import Order.LocalHJetsProfile
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Product kernels. The budget of each factor is its own L¹ bound in
units of the mass of the original kernel. -/
noncomputable section
open LJ Set Filter MeasureTheory Topology
open scoped Classical Convolution
namespace Orient.Swap.Jet.LocalBound
open Concrete

variable {ι : Type} [Fintype ι] {r M : ℝ} {k : ℕ} {g : ι → Plane → ℝ}

def factor (r : ℝ) (h : Plane → ℝ) (x : Plane) :=
  h (r⁻¹ • x) / (∫ y, kernel r y)

def bundle (r : ℝ) (g : ι → Plane → ℝ) (x : ι → Plane) :=
  ∏ i, factor r (g i) (x i)

abbrev times := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)

lemma rescale (hr : 0 < r) (x : Plane) : kernel 1 (r⁻¹ • x) = kernel r x := by
  rw [kernel,kernel,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,one_pow,
    div_one,div_eq_mul_inv,mul_comm]

lemma unit_norm : (∫ x, ‖kernel 1 x‖) ≤ 1 * unitMass := by
  have kn (x) : 0 ≤ kernel 1 x := by unfold kernel stepFn; split <;> positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg (kn _),one_mul,unitMass,le_refl]

private lemma factor_mass {h : Plane → ℝ} {b : ℝ} (hr : 0 < r)
    (bound : (∫ x, ‖h x‖) ≤ b * unitMass) : (∫ x, ‖factor r h x‖) ≤ b := by
  have pos := kernel_mass hr
  have mass : (∫ x, kernel r x) = r ^ Module.finrank ℝ Plane * unitMass := by
    simp only [← rescale hr]
    exact Measure.integral_comp_inv_smul_of_nonneg volume (kernel 1) hr.le
  simp only [factor,norm_div,Real.norm_of_nonneg pos.le]
  rw [integral_div,div_le_iff₀ pos,mass,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖h x‖) hr.le,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by ring)

lemma bundle_smooth (r : ℝ) (hg : ∀ i, Shape M k (g i)) : ContDiff ℝ 1 (bundle r g) := by
  unfold bundle
  apply contDiff_prod
  intro i _
  exact ((hg i).size.smooth.comp (show ContDiff ℝ 1 (fun v : ι → Plane => r⁻¹ • v i) by
    fun_prop)).div_const _

lemma bundle_compact (hr : 0 < r) (hg : ∀ i, Shape M k (g i)) :
    HasCompactSupport (bundle r g) := by
  let S := fun i => (fun y : Plane => r • y) '' tsupport (g i)
  have hs : IsCompact (univ.pi S) := isCompact_univ_pi fun i =>
    (hg i).size.compact.image (by fun_prop)
  refine hs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hs.isClosed)
  intro x hx i _
  refine ⟨r⁻¹ • x i,subset_tsupport (g i) ?_,smul_inv_smul₀ hr.ne' _⟩
  intro zero
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor,zero]))

lemma conv_bound {b : ι → ℝ} {K : ℝ} {F : (ι → Plane) → ℝ}
    (hr : 0 < r) (hg : ∀ i, Shape M k (g i)) (bk : 0 ≤ K)
    (h : ∀ i, (∫ x, ‖g i x‖) ≤ b i * unitMass) (hf : ∀ x, |F x| ≤ K) (x : ι → Plane) :
    |(F ⋆[times] bundle r g) x| ≤ (∏ i, b i)*K := by
  have ig : Integrable (bundle r g) :=
    (bundle_smooth r hg).continuous.integrable_of_hasCompactSupport (bundle_compact hr hg)
  have : (volume : Measure Plane).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := Plane)).measurePreserving.map_eq⟩
  have : (volume : Measure (ι → Plane)).IsNegInvariant :=
    Measure.pi.isNegInvariant (fun _ : ι => (volume : Measure Plane))
  rw [← convolution_flip,MeasureTheory.convolution_def,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ig.norm.mul_const K) ?_).trans ?_
  · filter_upwards with y
    change ‖F (x-y) * bundle r g y‖ ≤ ‖bundle r g y‖ * K
    rw [mul_comm,norm_mul,Real.norm_eq_abs (F _)]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ bk
  simp only [bundle,norm_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun i x => ‖factor r (g i) x‖)]
  exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    (fun i _ => factor_mass hr (h i))

def spur (i : ι) (c : ℝ) (d : Fin 2) : ι → Plane :=
  fun j => if j = i then c • axis d else 0

private lemma bundle_deriv (r c : ℝ) (hg : ∀ i, Shape M (k+1) (g i)) (i : ι)
    (d : Fin 2) {h : Plane → ℝ}
    (dh : ∀ x : Plane, ∀ b : ℝ,
      HasDerivAt (fun t : ℝ => g i (x+t • (b • axis d))) (b*h x) 0) (x : ι → Plane) :
    fderiv ℝ (bundle r g) x (spur i c d) =
      (r⁻¹*c) * bundle r (Function.update g i h) x := by
  let v := spur i c d
  have path : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have smooth := ((bundle_smooth r hg).differentiable one_ne_zero x).hasFDerivAt
  have der := (smooth.comp_hasDerivAt_of_eq 0 path (by simp)).deriv
  let P := ∏ j ∈ Finset.univ.erase i, factor r (g j) (x j)
  have expand (t : ℝ) : bundle r g (x+t • v) =
      g i (r⁻¹ • x i+t • ((r⁻¹*c) • axis d)) / (∫ y, kernel r y) * P := by
    rw [bundle,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [factor,Pi.add_apply,Pi.smul_apply,v,spur,ite_true]
      congr 2
      module
    exact Finset.prod_congr rfl fun j hj => by
      simp [v,spur,(Finset.mem_erase.mp hj).1]
  have expand' : bundle r (Function.update g i h) x = factor r h (x i) * P := by
    rw [bundle,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [← der,expand']
  simp only [Function.comp_def,expand]
  rw [(((dh (r⁻¹ • x i) (r⁻¹*c)).div_const (∫ y, kernel r y)).mul_const P).deriv]
  unfold factor
  ring

lemma conv_deriv {F : (ι → Plane) → ℝ} (hf : LocallyIntegrable F volume)
    (hr : 0 < r) (c : ℝ) (hg : ∀ i, Shape M (k+1) (g i)) (i : ι) (d : Fin 2)
    {h : Plane → ℝ} (dh : ∀ x : Plane, ∀ b : ℝ,
      HasDerivAt (fun t : ℝ => g i (x+t • (b • axis d))) (b*h x) 0) (x : ι → Plane) :
    HasDerivAt (fun t : ℝ => (F ⋆[times] bundle r g) (x+t • spur i c d))
      ((r⁻¹*c) * (F ⋆[times] bundle r (Function.update g i h)) x) 0 := by
  have s := bundle_compact hr hg
  have m := bundle_smooth r hg
  have path : HasDerivAt (fun t : ℝ => x+t • spur i c d) (spur i c d) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (spur i c d)).const_add x
  have hd := (s.hasFDerivAt_convolution_right times hf m x).comp_hasDerivAt_of_eq 0 path (by simp)
  rw [convolution_precompR_apply _ hf (s.fderiv ℝ) (m.continuous_fderiv one_ne_zero)] at hd
  have eq : (F ⋆[times] fun y => fderiv ℝ (bundle r g) y (spur i c d)) x =
      (r⁻¹*c) * (F ⋆[times] bundle r (Function.update g i h)) x := by
    rw [MeasureTheory.convolution_def,MeasureTheory.convolution_def,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change F y * (fderiv ℝ (bundle r g) (x-y) (spur i c d)) = _ * (F y * _)
    rw [bundle_deriv r c hg i d dh,mul_left_comm]
  rw [eq] at hd
  exact hd

end Orient.Swap.Jet.LocalBound
