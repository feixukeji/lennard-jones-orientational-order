import Orient.Couple.Generator
import Orient.Couple.Separation

/-! Minimize a weighted quadratic cost and compare it to each symmetric update.
Summing the directional variations supplies the separating inequalities. -/
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Orient.Couple
variable {d e k : ℕ} {K : Vec d → ℝ} {L : Vec e → ℝ}
  {P : Measure (Vec d)} {Q : Measure (Vec e)}

theorem stationary (A : Vec k →ₗᵢ[ℝ] Vec d) (B : Vec k →ₗᵢ[ℝ] Vec e)
    (hk : SmoothEnergy K) (hl : SmoothEnergy L)
    (hp : Boltzmann K P) (hq : Boltzmann L Q) :
    ∃ J, Coupled P Q J ∧ ∀ u : Vec k, (∫ z, obs K L A B u u z ∂J) = 0 := by
  have := hp.1
  have := hq.1
  apply simultaneous (fun u => obs K L A B u u) (fun u => controlled_obs A B hk hl hp hq u u)
  intro s w
  let E := fun J : Measure (Vec d × Vec e) =>
    ∑ u ∈ s, w u * ∫ z, quadTest A B u z ∂J
  have hc : ContinuousOn (fun J : ProbabilityMeasure (Vec d × Vec e) => E J) (plans P Q) :=
    continuousOn_finsetSum _ fun u _ =>
      continuousOn_const.mul (controlled_quad A B hk hl hp hq u).continuous
  obtain ⟨J,hj,hmin⟩ := (plans_compact P Q).exists_isMinOn (plans_nonempty P Q) hc
  have hJ : Coupled P Q (J : Measure (Vec d × Vec e)) := hj
  refine ⟨J,hJ,?_⟩
  have he (v : Vec k) :
      ∑ u ∈ s, w u * (⟪u,v⟫ * ∫ z, obs K L A B u v z ∂(J : Measure _)) ≤ 0 := by
    have ht : Tendsto (fun t : ℝ =>
        (E (update K L J (t • A v) (t • B v)) - E J) / t^2)
        (𝓝[>] 0) (𝓝 (∑ u ∈ s, w u * (-⟪u,v⟫ * ∫ z, obs K L A B u v z ∂(J : Measure _)))) := by
      unfold E
      simp only [← Finset.sum_sub_distrib, Finset.sum_div, ← mul_sub, mul_div_assoc]
      exact tendsto_finsetSum _ fun u _ => (generator A B hk hl hp hq hJ u v).const_mul _
    have hle : 0 ≤ ∑ u ∈ s, w u * (-⟪u,v⟫ * ∫ z, obs K L A B u v z ∂(J : Measure _)) := by
      apply ge_of_tendsto ht
      filter_upwards with t
      have hu := update_coupled hk.1.continuous hl.1.continuous hp hq hJ (t • A v) (t • B v)
      exact div_nonneg (sub_nonneg.mpr
        (hmin (a := ⟨_,prob_of_coupled hu⟩) hu)) (sq_nonneg _)
    simpa only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_nonneg] using hle
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have ht := Finset.sum_nonpos (s := Finset.univ) fun i _ => he (b i)
  rw [Finset.sum_comm] at ht
  simp_rw [← Finset.mul_sum] at ht
  simpa only [b, sum_obs A B hk hl hp hq hJ] using ht

end Orient.Couple
