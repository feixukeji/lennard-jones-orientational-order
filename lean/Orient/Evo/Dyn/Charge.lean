import Orient.Evo.Dyn.Uniformize

/-! New cost has a source term in the backward calculation. Positivity of
the last term suffices, even without a uniform bound on cost after n attempts. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Orient.Evo.Dyn

variable {K : ℝ} {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

lemma partial_le_one (k : 0 ≤ K) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ n ∈ Finset.range (N+1), coef K n t ≤ 1 := by
  have h := poisson _ (mul_nonneg k (sub_nonneg.mpr ht.2))
  have a := (ENNReal.sum_le_tsum (s := Finset.range (N+1))
    (f := fun n => ENNReal.ofReal (coef K n t))).trans_eq h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => coef_nonneg k n ht),
    ← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff zero_le_one] at a
  exact a

lemma partial_charge (k : 0 ≤ K) (h : Forward K F g)
    (hn : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ F n t) (hz : F 0 1 = 0)
    (g0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) {G : ℝ → ℝ}
    (dg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt G (g t) (Icc 0 1) t) (N : ℕ) :
    approx K F N 0 ≤ G 1 - G 0 := by
  have mono : MonotoneOn (fun t => approx K F N t + G t) (Icc 0 1) := by
    apply increasing (d := fun t => K*coef K N t*F (N+1) t -
      (∑ n ∈ Finset.range (N+1), coef K n t)*g t + g t)
    · exact fun t ht => (approx_deriv h N ht).add (dg t ht)
    intro t ht
    linarith [mul_le_of_le_one_left (g0 t ht) (partial_le_one k N ht),
      mul_nonneg (mul_nonneg k (coef_nonneg k N ht)) (hn (N+1) _ ht)]
  have d := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [approx_one,hz,zero_add] at d
  exact le_sub_iff_add_le.mpr d

theorem charge_poisson (k : 0 ≤ K) (h : Forward K F g)
    (hn : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ F n t) (hz : F 0 1 = 0)
    (g0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) (cg : ContinuousOn g (Icc 0 1)) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-K)*K^n/n.factorial) * ENNReal.ofReal (F n 0) ≤
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (g t) := by
  let G := fun t => ∫ u in (0:ℝ)..t, g u
  have dg (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt G (g t) (Icc 0 1) t := by
    have : Fact (t ∈ Icc (0:ℝ) 1) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (cg.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht)).intervalIntegrable
      (cg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cg t ht)
  have t : G 1 - G 0 = ∫ u in Icc (0:ℝ) 1, g u := by
    simp only [G,intervalIntegral.integral_same,sub_zero,
      intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n =>
    have e := ENNReal.ofReal_le_ofReal (partial_charge k h hn hz g0 dg n)
    rw [t,ofReal_integral_eq_lintegral_ofReal (cg.integrableOn_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu => g0 u hu),approx,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (coef_nonneg k _ z) (hn i _ z))] at e
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) e
    rw [ENNReal.ofReal_mul (coef_nonneg k i z)]
    simp [coef]

end Orient.Evo.Dyn
