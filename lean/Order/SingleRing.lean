import Order.AnnularDeficit
import Order.LossRegion

/-! A finite product of covers can be used even when different
annuli call for different tests and address lengths. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec

lemma single_ring {α ι Ω : Type} [MeasurableSpace α] [Fintype ι]
    {P : α → Prop} (L : Ω → ℝ) (loss fee : Ω → ι → ℝ)
    (allowed : Set α → Ω → Prop)
    (mono : ∀ S T, S ⊆ T → ∀ q, allowed S q → allowed T q)
    (total : ∀ q, (∑ i, loss q i) ≤ L q)
    (bad : ∀ (J : Type) [Fintype J] (S : J → Set α), (∀ i, MeasurableSet (S i)) →
      (∀ x, P x → ∃ i, x ∈ S i) → ∀ t : J → ℝ, (∑ i, exp (-t i)) ≤ 1 →
        ∃ i q, allowed (S i) q ∧ L q < t i + ∑ k, fee q k) :
    ∃ k, ∀ (J : Type) [Fintype J] (S : J → Set α), (∀ i, MeasurableSet (S i)) →
      (∀ x, P x → ∃ i, x ∈ S i) → ∀ t : J → ℝ, (∑ i, exp (-t i)) ≤ 1 →
        ∃ i q, allowed (S i) q ∧ loss q k < t i + fee q k := by
  by_contra none
  have choose_test (k : ι) : ∃ (J : Type) (_ : Fintype J) (S : J → Set α) (t : J → ℝ),
      (∀ i, MeasurableSet (S i)) ∧ (∀ x, P x → ∃ i, x ∈ S i) ∧
      (∑ i, exp (-t i)) ≤ 1 ∧ ∀ i q, allowed (S i) q → t i + fee q k ≤ loss q k := by
    by_contra h
    apply none
    refine ⟨k,fun J inst S m cover t small => ?_⟩
    by_contra no
    exact h ⟨J,inst,S,t,m,cover,small,fun i q a => le_of_not_gt fun e => no ⟨i,q,a,e⟩⟩
  choose J inst S t m cover small control using choose_test
  let _ : ∀ k, Fintype (J k) := inst
  let E (v : ∀ k, J k) := ⋂ k, S k (v k)
  have all (x) (hx : P x) : ∃ v, x ∈ E v := by
    choose v hv using fun k => cover k x hx
    exact ⟨v,Set.mem_iInter.mpr hv⟩
  obtain ⟨v,q,hq,cheap⟩ := bad _ E (fun _ => MeasurableSet.iInter fun _ => m _ _)
    all (fun v => ∑ k, t k (v k)) (address_sum J t small)
  rw [← sum_add_distrib] at cheap
  exact cheap.not_ge ((sum_le_sum fun k _ =>
    control k (v k) q (mono _ _ (Set.iInter_subset _ k) _ hq)).trans (total q))

end Orient.Rec
