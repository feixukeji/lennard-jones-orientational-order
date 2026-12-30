import Order.VolumeSourceGeometry

/-! Comparison on the common disc. Up to half the depth the weight
changes by a bounded factor. Beyond half the depth we use the tail of
the sixth-power kernel and the uniform upper bound on the weight. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Source
open Concrete Thin

def localCost (a : Params) := (100*K₀ a)^2 * Real.pi
def convolutionCost := 32*mass + 2*tailCost
def insideCost (a : Params) := localCost a + convolutionCost + Real.pi

variable {D : Disc} {x u : Plane}

private lemma compare_weight (hx : x ∈ Metric.closedBall D.z D.R)
    (hu : u ∈ Metric.closedBall D.z D.R) (small : 2*‖x-u‖ ≤ depth D x) :
    weight D u ≤ 32 * weight D x := by
  have dp := zero_lt_one.trans_le (depth_one hx)
  have du := zero_lt_one.trans_le (depth_one hu)
  have le : depth D x ≤ 2 * depth D u := by
    have tri := norm_sub_le_norm_sub_add_norm_sub u x D.z
    rw [norm_sub_rev u x] at tri
    unfold depth at *
    linarith
  refine (weight_le hu).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (depth_le_weight D x) (by norm_num : (0:ℝ) ≤ 32)))
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le le 4)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private def major (D : Disc) (x u : Plane) :=
  32 * weight D x * kernel x u + 2 * tail x (depth D x) u

private lemma convolution_le (hx : x ∈ Metric.closedBall D.z D.R)
    (hu : u ∈ Metric.closedBall D.z D.R) :
    weight D u / (1+‖x-u‖)^6 ≤ major D x u := by
  rw [div_eq_mul_inv, ← kd_six]
  change weight D u * kernel x u ≤ _
  by_cases small : 2*‖x-u‖ ≤ depth D x
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (compare_weight hx hu small) (kernel_nn _ _))
      (mul_nonneg (by norm_num) (tail_nn ..))
  have bound : weight D u ≤ 2 := (weight_le hu).trans
    (div_le_self (by norm_num) (one_le_pow₀ (depth_one hu)))
  have far := tail_le (x := x) (u := u) (zero_lt_one.trans_le (depth_one hx)) (by linarith)
  exact le_add_of_nonneg_of_le
    (mul_nonneg (mul_nonneg (by norm_num) (weight_nn ..)) (kernel_nn ..))
    (mul_le_mul bound far (kernel_nn ..) (by norm_num))

private lemma convolution (hx : x ∈ Metric.closedBall D.z D.R) (A : Set Plane) :
    IntegrableOn (major D x) A ∧
    (∫ u in A, major D x u) ≤ convolutionCost * weight D x := by
  have dp := zero_lt_one.trans_le (depth_one hx)
  have i := (kernel_int x).const_mul (32 * weight D x)
  have j := (tail_int x dp).const_mul 2
  have all : Integrable (major D x) volume := i.add j
  refine ⟨all.integrableOn, (setIntegral_le_integral all (.of_forall fun u => ?_)).trans ?_⟩
  · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (weight_nn ..)) (kernel_nn ..))
      (mul_nonneg (by norm_num) (tail_nn ..))
  unfold major
  rw [integral_add i j, integral_const_mul, integral_const_mul, kernel_mass, tail_mass x dp]
  have b := mul_le_mul_of_nonneg_left (depth_le_weight D x) tailCost_nn
  rw [mul_one_div] at b
  unfold convolutionCost
  linarith only [b]

private lemma remainder (a : Params) (j : ℕ) (hx : x ∈ Metric.closedBall D.z D.R) :
    (∫ _ in common a j D, 1/(1+D.R)^6) ≤ Real.pi * weight D x := by
  have rn := D.nonneg
  have ar := (measureReal_mono (μ := volume) (common_sub a j D)
    measure_closedBall_lt_top.ne).trans_eq (disc_area D.z rn)
  have e : D.R^2 * (1/(1+D.R)^6) ≤ Compare.floorWeight D := by
    unfold Compare.floorWeight
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ rn (le_add_of_nonneg_left zero_le_one) 2) (by positivity)).trans_eq ?_
    rw [← pow_add]
  rw [setIntegral_const, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ar (by positivity)).trans ?_
  rw [mul_comm (D.R^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.trans (Compare.lower hx)) Real.pi_pos.le

theorem cost_bound (a : Params) (j : ℕ) (hr : 1 ≤ (a.R j:ℝ))
    (hx : x ∈ Metric.closedBall D.z D.R) :
    ∃ H : Plane → ℝ, IntegrableOn H (common a j D) ∧
      (∀ u ∈ common a j D, cost a j D u x ≤ H u) ∧
      (∫ u in common a j D, H u) ≤ insideCost a * (a.R j:ℝ)^2 * weight D x := by
  let A := common a j D
  let S := Metric.closedBall x (nearRadius a j)
  let f := S.indicator (fun _ => weight D x)
  have sm : MeasurableSet S := measurableSet_closedBall
  have fi : IntegrableOn f A := (integrableOn_const (C := weight D x) (common_fin a j D)).indicator sm
  have fl : (∫ u in A, f u) ≤ localCost a * (a.R j:ℝ)^2 * weight D x := by
    unfold f
    rw [setIntegral_indicator sm, setIntegral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (weight_nn ..)
    refine (measureReal_mono inter_subset_right (show volume S ≠ ⊤ from
      measure_closedBall_lt_top.ne)).trans_eq ?_
    rw [disc_area x (near_nn a j)]
    unfold localCost nearRadius
    ring
  obtain ⟨mi, ml⟩ := convolution hx A
  have ci := integrableOn_const (C := 1/(1+D.R)^6) (common_fin a j D)
  refine ⟨fun u => f u + major D x u + 1/(1+D.R)^6, (fi.add mi).add ci, ?_, ?_⟩
  · intro u hu
    have eq : (if ‖x-u‖ ≤ nearRadius a j then weight D x else 0) = f u := by
      simp only [f, S, indicator, Metric.mem_closedBall, dist_comm u x, dist_eq_norm]
    rw [cost, eq]
    exact add_le_add (add_le_add le_rfl (convolution_le hx (common_sub a j D hu))) le_rfl
  have fm : IntegrableOn (fun u => f u + major D x u) (common a j D) := fi.add mi
  change (∫ u in A, f u + major D x u + 1/(1+D.R)^6) ≤ _
  rw [integral_add fm ci, integral_add fi mi]
  refine (add_le_add (add_le_add fl ml) (remainder a j hx)).trans ?_
  have cn : 0 ≤ convolutionCost := by
    have := mass_nn
    have := tailCost_nn
    unfold convolutionCost
    positivity
  have l := mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n := 2))
    (mul_nonneg (add_nonneg cn Real.pi_pos.le) (weight_nn D x))
  unfold insideCost
  linarith only [l]

end Orient.Evo.Volume.Source
