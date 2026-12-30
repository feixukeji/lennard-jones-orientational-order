import Orient.Swap.Str.Concentration
import Orient.Couple

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Orient.Swap.Str

theorem typical_linear {d : ℕ} {G : Gibbs d} {c v : ℝ} (hc : 0 < c) (strong : G.Strong c)
    (L : Vec d →L[ℝ] Vec 4) (center : (∫ x, L x ∂G.P) = 0)
    (hv : 0 < v) (lip : ∀ x, ‖L x‖^2 ≤ v*‖x‖^2) (small : v/c*2*series 1 ≤ 1/512) :
    (1:ℝ)/2 ≤ G.P.real {x | ‖L x‖ ≤ 1/8} := by
  have int : Integrable L G.P := L.integrable_comp (G.lp.integrable one_le_two)
  have component (i : Fin 4) :
      Integrable (fun x => (L x i)^2) G.P ∧ (∫ x, (L x i)^2 ∂G.P) ≤ 1/512 := by
    let proj : Vec 4 →L[ℝ] ℝ := EuclideanSpace.proj i
    have zero : (∫ x, proj (L x) ∂G.P) = 0 := by
      rw [proj.integral_comp_comm int, center, map_zero]
    have bound (x y : Vec d) : (L x i - L y i)^2 ≤ v*‖x-y‖^2 := by
      have e := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L x-L y) i) 2
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, ← map_sub] at e
      exact e.trans (lip (x-y))
    have t := G.variance midpointTransport hc strong (f := fun x => L x i)
      (proj.continuous.measurable.comp L.continuous.measurable) (proj.integrable_comp int)
      zero hv bound
    exact ⟨t.1, t.2.trans small⟩
  have sq : Integrable (fun x => ‖L x‖^2) G.P ∧ (∫ x, ‖L x‖^2 ∂G.P) ≤ 1/128 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have each (i : Fin 4) (_ : i ∈ Finset.univ) := (component i).1
    refine ⟨integrable_finsetSum _ each, ?_⟩
    rw [integral_finsetSum _ each]
    exact (Finset.sum_le_sum fun i _ => (component i).2).trans (by norm_num)
  have tail := (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun x => sq_nonneg ‖L x‖) sq.1 ((1/8:ℝ)^2)).trans sq.2
  have bad : G.P.real {x | ‖L x‖ ≤ 1/8}ᶜ ≤ 1/2 := by
    refine (measureReal_mono (μ := G.P) (s₂ := {x | (1/8:ℝ)^2 ≤ ‖L x‖^2}) ?_).trans ?_
    · intro x hx
      change ¬ ‖L x‖ ≤ 1/8 at hx
      exact pow_le_pow_left₀ (by norm_num) (le_of_not_ge hx) 2
    linarith only [tail]
  rw [probReal_compl_eq_one_sub (measurableSet_le L.continuous.measurable.norm measurable_const)]
    at bad
  linarith only [bad]

end Orient.Swap.Str
