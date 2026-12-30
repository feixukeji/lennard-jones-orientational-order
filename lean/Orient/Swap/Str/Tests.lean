import Orient.Swap.Str.Blocks

/-! The actual rectangular and contrast tests charged at the source.
The operations in `field` and `cut` do not change a tested mean except
for rotation and the scale factor √β. -/
noncomputable section
open LJ LJ.Local Orient.Concrete Set MeasureTheory Filter
open scoped Classical
namespace Orient.Swap.Str

variable {a : Params} {j k : ℕ} {l : ℝ} {p : Period} {ν : Channel}
  {X T : Patch} {D V U : Finset Lattice} {B : Finset (Finset Lattice)}

lemma margin_old (hr : 0 < (a.R j:ℝ))
    (test : regularity a j X T ≠ 0)
    {v : Lattice} (hv : 2*a.R j ≤ rad v) (hg : 4*rad v ≤ 23*a.R j)
    (hk : k ≤ a.topBit j) {z : ℝ} (hz : z ∈ lengths X v k) :
    1/(a.R j:ℝ) < 1-Real.sqrt (2^k)*z/a.b := by
  simp only [regularity,ne_eq,mul_eq_zero,not_or] at test
  have m : v ∈ (patch (a.R j) true).filter
      (fun v => 2*a.R j ≤ rad v ∧ 4*rad v ≤ 23*a.R j) :=
    Finset.mem_filter.mpr ⟨in_patch (by omega) (by omega),hv,hg⟩
  have ne := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp test.1.2 v m)
    k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [div_lt_iff₀' hr]
  by_contra! bad
  apply ne
  exact List.prod_eq_zero (List.mem_map.mpr ⟨z,hz,
    step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (by norm_num))⟩)

def testSize (a : Params) (j k : ℕ) :=
  a.C₁*a.lam*((a.R j:ℝ)/mesh a (a.R j) k)^(1/8:ℝ)

lemma mean_old (pos : 0 < testSize a j k) (test : regularity a j X T ≠ 0)
    (hk : k ∈ Finset.Icc 1 (last a j)) (hd : D ∈ rectangles a (a.R j) k) :
    ‖mean D (X-T)‖ ≤ 2*testSize a j k := by
  simp only [regularity,ne_eq,mul_eq_zero,not_or] at test
  exact cap_support pos fun h => Finset.prod_ne_zero_iff.mp test.2 _ hk
    (List.prod_eq_zero (List.mem_map.mpr ⟨D,hd,h⟩))

lemma mean_field (sub : D ⊆ supplied (a.R j) true false) (inc : D ⊆ U) :
    ‖mean D (cut U (field a j l p ν X))‖ =
      Real.sqrt a.β * ‖mean D (X-motion (a.R j) l p ν)‖ := by
  let r := (rotP (angle (a.R j) p ν)).symm
  have e : mean D (cut U (field a j l p ν X)) =
      Real.sqrt a.β • r (mean D (X-motion (a.R j) l p ν)) := by
    rw [mean,mean,map_smul,smul_comm (Real.sqrt a.β),map_sum]
    apply congrArg (fun z : Plane => (D.card:ℝ)⁻¹ • z)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [cut,ite_eq_left (inc hv),field,ite_eq_left (sub hv)]
  rw [e,norm_smul,LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma total_card {h : ℝ} (b : Partition V h B) : ∑ D ∈ B, (D.card:ℝ) = V.card := by
  simpa using b.sum (fun _ => 1)

lemma old_averages (pos : 0 < testSize a j k)
    (test : regularity a j X (motion (a.R j) l p ν) ≠ 0) (hk : k ∈ Finset.Icc 1 (last a j))
    {h : ℝ} (b : Partition V h B) (tested : ∀ D ∈ B, D ∈ rectangles a (a.R j) k)
    (inc : V ⊆ U) (sub : U ⊆ supplied (a.R j) true false) (hb : 0 < a.β) :
    averages B (cut U (field a j l p ν X)) ≤
      400*V.card*a.β*(testSize a j k)^2 := by
  let Y := cut U (field a j l p ν X)
  have d (D) (hd : D ∈ B) : D.card*‖mean D Y‖^2 ≤ D.card*(a.β*(2*testSize a j k)^2) := by
    have du := (b.sub hd).trans inc
    rw [mean_field (du.trans sub) du,mul_pow,Real.sq_sqrt hb.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mean_old pos test hk (tested D hd)) _) hb.le)
      (by positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum d) (by norm_num : (0:ℝ) ≤ 100)).trans_eq ?_
  rw [← Finset.sum_mul,total_card b]
  ring

lemma expected_averages {h : ℝ} {P : Measure Patch} [IsProbabilityMeasure P]
    {C M : ℝ} (b : Partition V h B) (hp : BoundedOn P V M)
    (avg : ∀ D ∈ B, (∫ z, ‖mean D z‖^2 ∂P) ≤ C) :
    (∫ z, averages B z ∂P) ≤ 100*V.card*C := by
  have i (D) (d : D ∈ B) : Integrable (fun z => D.card*‖mean D z‖^2) P := by
    refine (integrable_const (D.card*M^2)).mono' (by unfold mean; fun_prop) ?_
    filter_upwards [hp] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mean_square D z).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hv => pow_le_pow_left₀ (norm_nonneg _)
      (hz v (b.sub d hv)) 2
  unfold averages
  rw [integral_const_mul,integral_finsetSum _ i,mul_assoc,← total_card b,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun D hd => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (avg D hd) (by positivity)

end Orient.Swap.Str
