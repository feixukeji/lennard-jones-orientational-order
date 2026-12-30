import Order.Disintegrate
import Order.SwapEntropy

/-! The input to the exchange is a pair of full probability laws. No
density factorization or entropy bound on a conditional law is required. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Orient.Swap

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  {ρ : Measure A} {σ : Measure B} {τ : Measure C} {υ : Measure D}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] [IsProbabilityMeasure υ]
  {T : A × B → C × D} {d : ℕ} {P : Measure (Vec d × A)} {Q : Measure (Vec d × B)}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {a b : ℝ}

/-- Lemma 7.2. The first coordinates are the two strips after the same
linear change of coordinates. `T` acts on the two lists of remaining
variables with their reference measures, including the particle counts. -/
theorem exchange_entropy (hp : jointEntropy ρ P a) (hq : jointEntropy σ Q b)
    (mp : MemLp id 2 (P.map Prod.fst)) (mq : MemLp id 2 (Q.map Prod.fst))
    {M : Vec d →L[ℝ] Vec d} (hm : ‖M‖ < 1)
    (ht : MeasurePreserving T (ρ.prod σ) (τ.prod υ)) :
    ∃ L : Measure ((Vec d × Vec d) × A × B), IsProbabilityMeasure L ∧
      L.map (stripOutput Prod.fst Prod.fst) = P ∧ L.map (stripOutput Prod.snd Prod.snd) = Q ∧
      Coupled (P.map Prod.fst) (Q.map Prod.fst) (L.map Prod.fst) ∧
      (∀ J, Coupled (P.map Prod.fst) (Q.map Prod.fst) J → cost (L.map Prod.fst) ≤ cost J) ∧
      ∃ h k : ℝ, jointEntropy τ (L.map (stripOutput (mix M) (Prod.fst ∘ T))) h ∧
        jointEntropy υ (L.map (stripOutput (mix (-M)) (Prod.snd ∘ T))) k ∧ a+b ≤ h+k := by
  obtain ⟨_,ep,kp,f,hf,nf,ef⟩ := disintegrate_entropy hp mp
  obtain ⟨_,eq,kq,g,hg,ng,eg⟩ := disintegrate_entropy hq mq
  obtain ⟨J,c,o,m,l,r,h₁,h₂,h,k,i,j,u,v,s⟩ := swap_entropy ep eq hm hf hg nf ng
    (by rw [← ef]; exact kp) (by rw [← eg]; exact kq) ht
  have := Couple.prob_of_coupled c
  have strip := (attach_marginals (J := J) (ρ := ρ) (σ := σ) hf hg
    (by rw [c.1]; exact nf) (by rw [c.2]; exact ng)).1
  rw [← ef] at i l
  rw [← eg] at j r
  refine ⟨_,m,l,r,by rw [strip]; exact c,by rw [strip]; exact o,h,k,u,v,?_⟩
  rwa [hp.2.2.trans i.2.2.symm,hq.2.2.trans j.2.2.symm]

end Orient.Swap
