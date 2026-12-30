import Order.PhysicalFamily

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib

variable {d : ℕ} {K F : Vec d → ℝ} {t : ℝ}

lemma MassPath.mean_energy (P : MassPath F) (ht : 0 < t) :
    (∫ z, P.energy t z ∂probability (P.energy t)) =
      ∫ z, massive F t z ∂probability (P.energy t) := by
  have hp := probability_gibbs (P.regular ht)
  have := hp.1
  have second := gibbs_second (P.regular ht) hp
  have lin : Integrable (fun z => ⟪P.tilt t,z⟫) (probability (P.energy t)) :=
    (innerSL ℝ (P.tilt t)).integrable_comp (second.integrable (by norm_num))
  change (∫ z, massive F t z - ⟪P.tilt t,z⟫ ∂probability (P.energy t)) = _
  rw [integral_sub (integrable_energy (P.smooth t ht) second) lin,
    Pinned.centered_mean_zero P ht (P.tilt t),sub_zero]

theorem MassPath.tangent_pressure (P : MassPath K) (Q : MassPath F) (ht : 0 < t)
    (a : Physical d) (eq : a.total = massive F t)
    (u : Tangent (P.energy t) (probability (P.energy t)) a) :
    Q.logZ t ≤ P.logZ t + u.expense := by
  have hp := probability_gibbs (P.regular ht)
  have := hp.1
  have := (probability_gibbs (Q.regular ht)).1
  have ent := gibbs_entropy (Q.regular ht) (P := probability (Q.energy t))
    (integralZ_pos (Q.regular ht)) rfl
  obtain ⟨J,hj,_,grad⟩ := entropy_gradient midpointTransport (P.regular ht)
    (P := probability (P.energy t)) (integralZ_pos (P.regular ht)) rfl ent
  have int : Integrable a.total (probability (Q.energy t)) := by
    rw [eq]
    exact integrable_energy (Q.smooth t ht) ent.2.1
  have bound := u.work_bound brascampLieb (P.regular ht) hp (P.center t ht)
    ent.2.1 (Q.center t ht) int hj
  rw [eq,← Q.mean_energy ht] at bound
  unfold MassPath.logZ
  linarith only [grad,bound]

end Orient.Vib
