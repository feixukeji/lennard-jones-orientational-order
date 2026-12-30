import LJLow.CrTiltBound

/-! # Lemma 11.6. Summing regional energy bounds over disjoint squares -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair Classical
variable {m n ℓ β γ : ℝ} {G : Ker} {N : ℕ} {S : Finset Site} {x : Mob N}

private lemma indicator_sum {Q : Finset Plane} {A : Plane → Set Plane} {D : Set Plane}
    (hd : (Q : Set Plane).PairwiseDisjoint A) (hs : ∀ q ∈ Q, A q ⊆ D)
    (z : Plane) {v : ℝ} (hv : 0 ≤ v) :
    (∑ q ∈ Q, if z ∈ A q then v else 0) ≤ if z ∈ D then v else 0 := by
  by_cases h : ∃ q ∈ Q, z ∈ A q
  · obtain ⟨q,hq,hz⟩ := h
    rw [Finset.sum_eq_single_of_mem q hq,ite_eq_left hz,ite_eq_left (hs _ hq hz)]
    intro p hp hne
    exact ite_eq_right (fun h => Set.disjoint_left.mp (hd hp hq hne) h hz)
  · rw [Finset.sum_eq_zero (fun q hq => ite_eq_right (fun hh => h ⟨q,hq,hh⟩))]
    split <;> first | assumption | rfl

lemma energy_sum (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hg : P.K.Minorant G γ) (hi : Function.Injective (atTag (S := S) ℓ x))
    {Q : Finset Plane} {A : Plane → Set Plane} {D : Set Plane}
    (hd : (Q : Set Plane).PairwiseDisjoint A) (hs : ∀ q ∈ Q, A q ⊆ D)
    (hmA : ∀ q ∈ Q, MeasurableSet (A q)) (hmD : MeasurableSet D) :
    ∑ q ∈ Q, energy P G (frY ℓ S x) (A q) ≤ energy P G (frY ℓ S x) D := by
  let Y := frY ℓ S x
  have hs' : ∀ q ∈ Q, Summable (pairTerm P Y (A q)) := fun _ _ => pair_summable P hl hi _
  unfold energy
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Summable.tsum_finsetSum hs']
    refine Summable.tsum_le_tsum (fun p => ?_) (summable_sum hs') (pair_summable P hl hi _)
    exact indicator_sum hd hs p.val.1 (P.w_nonneg (sub_ne_zero.mpr p.property.2.2))
  · let f := fun z => signal G Y z ^ 2
    have hf : Integrable f := (energy_total P hn hm hl hi hg).1
    have h1 : ∀ q ∈ Q, Integrable ((A q).indicator f) := fun q hq => hf.indicator (hmA q hq)
    rw [Finset.sum_congr rfl (fun q hq => (integral_indicator (hmA q hq) (f := f)).symm),
      ← integral_finsetSum _ h1, ← integral_indicator hmD]
    refine integral_mono (integrable_finsetSum _ h1) (hf.indicator hmD) (fun z => ?_)
    simp only [Set.indicator_apply]
    exact indicator_sum hd hs z (sq_nonneg _)

def ringRegion (q : Plane) (M ρ : ℝ) := Sq q M \ Sqi q M (18*ρ)

lemma ring_sum (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hg : P.K.Minorant G γ) (hi : Function.Injective (atTag (S := S) ℓ x))
    {Q : Finset Plane} {M ρ : ℝ} (hρ : 0 < ρ)
    (hQ : (Q : Set Plane).PairwiseDisjoint fun q => Sq q M) :
    ∑ q ∈ Q, energy P G (frY ℓ S x) (ringRegion q M ρ) ≤
      energy P G (frY ℓ S x) (interiors Q M (18*ρ))ᶜ := by
  refine energy_sum P hn hm hl hg hi
    (fun _ hp _ hq hne => (hQ hp hq hne).mono sdiff_subset sdiff_subset) ?_
    (fun q _ => (measurableSet_Sq q M).diff (isClosed_Sqi _ _ _).measurableSet)
    (interiors_compact _ _ _).measurableSet.compl
  intro q hq z hz h
  obtain ⟨p,hp,hh⟩ := mem_iUnion₂.mp h
  by_cases he : q = p
  · subst p; exact hz.2 hh
  · exact Set.disjoint_left.mp (hQ hq hp he) hz.1 (Sqi_subset (by positivity) hh)

end LJ.Low.Index
