import Order.ExitSum
import Order.RingPayment
import Order.PriceFibre

noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Rec

private lemma ring_union_card (j : ℕ) (T : ℕ → Finset Plane) :
    (((range j).biUnion fun i => (T i).image fun c => (i,c)).card:ℝ) =
      ∑ i ∈ range j, ((T i).card:ℝ) := by
  have dis : (range j : Set ℕ).PairwiseDisjoint (fun i => (T i).image fun c => (i,c)) := by
    intro i _ k _ ne
    refine disjoint_left.mpr fun u hi hk => ?_
    obtain ⟨c,_,rfl⟩ := mem_image.mp hi
    obtain ⟨d,_,eq⟩ := mem_image.mp hk
    exact ne (congrArg Prod.fst eq.symm)
  rw [card_biUnion dis,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]

lemma all_rings_card (r : Run) (j : ℕ) (p : Period) (X : Cloud) (N : ℕ → Finset Plane) :
    ((allRings r j p X N).card:ℝ) = nClean r j p X N := by
  exact ring_union_card j (clean r j p X N)

theorem successful_exit : Uniform D fun r _ => ∀ j, r.Spaced j → ∀ p X,
    r.admissible j p X → ∀ N : ℕ → Finset Plane, ∀ Y : Cloud, ∀ S ⊆ allRings r j p X N,
    (∀ u ∈ S, discSuccess r u.1 p Y u.2) →
    S.card * (8*r.a.c₂*r.a.β) ≤ exits r j p Y := by
  intro w
  filter_upwards [exit_sum w] with a pay
  intro ha hv hc U hu j sp p X hx N Y S sub success
  let r := D.run a U
  let T (i : ℕ) := (clean r j p X N i).filter fun c => (i,c) ∈ S
  have split : S = (range j).biUnion fun i => (T i).image fun c => (i,c) := by
    ext ⟨i,c⟩
    constructor
    · intro h
      obtain ⟨lt,mem⟩ := in_rings.mp (sub h)
      exact mem_biUnion.mpr ⟨i,mem_range.mpr lt,mem_image.mpr ⟨c,mem_filter.mpr ⟨mem,h⟩,rfl⟩⟩
    intro h
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
    obtain ⟨d,hd,eq⟩ := mem_image.mp hk
    exact eq ▸ (mem_filter.mp hd).2
  have size : (S.card:ℝ) = ∑ i ∈ range j, ((T i).card:ℝ) :=
    (congrArg (fun s : Finset (ℕ × Plane) => (s.card:ℝ)) split).trans (ring_union_card j T)
  rw [size,sum_mul]
  exact pay ha hv hc U hu j sp p X hx N Y T
    (fun _ _ _ h => (mem_filter.mp (mem_filter.mp h).1).1)
    (fun i _ c h => success (i,c) (mem_filter.mp h).2)

end Orient.Rec
