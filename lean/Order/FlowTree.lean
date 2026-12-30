import Orient.Thin.Prune
import Orient.Evo.Linear
import Order.FlowTreeIntegral

/-! Tree estimates for the differentiated right hand side of (8.2).
The list indexes occurrences, so coincident positions are allowed. -/
noncomputable section
open LJ Set MeasureTheory
open scoped Classical
namespace Orient.Evo

namespace FlowTree
open Thin

private lemma same_positions {L L' : List Plane} (e : L.Perm L') :
    L.toFinset = L'.toFinset := by
  ext x
  rw [List.mem_toFinset,List.mem_toFinset]
  exact e.mem_iff

lemma permute (p : Period) {L L' : List Plane} (h : L.length ≤ 8) (e : L.Perm L') :
    flowTree p L ≤ count * flowTree p L' := by
  rcases Nat.eq_zero_or_pos L.length with he|he
  · have eq : L = L' :=
      (List.length_eq_zero_iff.mp he).trans (List.length_eq_zero_iff.mp (e.length_eq.symm.trans he)).symm
    rw [eq]
    exact le_mul_of_one_le_left (pos _ _).le count_one
  refine sum_terms p h (pos _ _).le fun f hf => ?_
  exact (grow_term p (L := L) ⟨0,he⟩ rfl hf).le_tree (same_positions e)

lemma glue (p : Period) (z : Plane) {L A B : List Plane} (h : L.length ≤ 7)
    (e : L.Perm (A ++ B)) :
    flowTree p (z::A) * flowTree p (z::B) ≤ count * count * flowTree p (z::L) := by
  have size := e.length_eq
  rw [List.length_append] at size
  have ha : (z::A).length ≤ 8 := by rw [List.length_cons]; omega
  have hb : (z::B).length ≤ 8 := by rw [List.length_cons]; omega
  have eq : insert z A.toFinset ∪ insert z B.toFinset = (z::L).toFinset := by
    rw [List.toFinset_cons,same_positions e,List.toFinset_append,Finset.insert_union_distrib]
  rw [expansion,expansion,Finset.sum_mul,mul_assoc count]
  refine sum_bound ha (mul_nonneg (zero_le_one.trans count_one) (pos _ _).le) fun f hf => ?_
  rw [Finset.mul_sum]
  refine sum_bound hb (pos _ _).le fun g hg => ?_
  exact ((grow_cons p (L := A) (z := z) hf).join (grow_cons p (L := B) (z := z) hg)).le_tree eq

lemma attach (p : Period) (z : Plane) {x : Plane} {L : List Plane}
    (h : L.length ≤ 7) (hx : x ∈ L) :
    flowTree p L * K6 p x z ≤ count * flowTree p (z::L) := by
  rw [expansion,Finset.sum_mul]
  refine sum_bound (h.trans (by decide)) (pos _ _).le fun f hf => ?_
  have t := grow_term p (L := L) ⟨0,List.length_pos_of_mem hx⟩ rfl hf
  rw [mul_comm,K6_symm]
  exact (t.add z (List.mem_toFinset.mpr hx)).le_tree List.toFinset_cons.symm

end FlowTree

open FlowTree in
theorem flow_tree :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Period, 4 < p.L →
    (∀ L : List Plane, L.length ≤ 8 → 0 < flowTree p L ∧ flowTree p L ≤ K) ∧
    (∀ L L' : List Plane, L.length ≤ 8 → L.Perm L' → flowTree p L ≤ K * flowTree p L') ∧
    (∀ (z : Plane) (L A B : List Plane), L.length ≤ 7 → L.Perm (A ++ B) →
      flowTree p (z :: A) * flowTree p (z :: B) ≤ K * flowTree p (z :: L)) ∧
    (∀ (z x : Plane) (L : List Plane), L.length ≤ 7 → x ∈ L →
      flowTree p L * Thin.K6 p x z ≤ K * flowTree p (z :: L)) ∧
    (∀ (z y : Plane) (L : List Plane), L.length ≤ 7 →
      (∀ x ∈ L, 2*sepDist p y z ≤ sepDist p x z) →
      flowTree p (y :: L) ≤ K * flowTree p (z :: L)) ∧
    (∀ L : List Plane, 1 ≤ L.length → L.length ≤ 7 →
      IntegrableOn (fun z => flowTree p (z :: L)) p.domain ∧
      (∫ z in p.domain, flowTree p (z :: L)) ≤ K * flowTree p L) := by
  let N := FlowTree.count
  let I := N * FlowTree.loss * (7 * Thin.Cluster.cost)
  let K := max (max N (N * N)) (max FlowTree.loss I)
  have c : N ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have g : N * N ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have d : FlowTree.loss ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have t : I ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,count_one.trans c,fun p hp => ?_⟩
  have scale {a : ℝ} (ha : a ≤ K) (L : List Plane) :
      a * flowTree p L ≤ K * flowTree p L :=
    mul_le_mul_of_nonneg_right ha (pos p L).le
  refine ⟨fun L h => ⟨pos p L,(upper p h).trans c⟩,
    fun _ _ h e => (permute p h e).trans (scale c _),
    fun z _ _ _ h e => (glue p z h e).trans (scale g _),
    fun z _ _ h hx => (attach p z h hx).trans (scale c _),
    fun _ _ _ h far => (move_root h far).trans (scale d _),?_⟩
  intro L lo hi
  obtain ⟨it,b⟩ := FlowTree.integrate hp lo hi
  exact ⟨it,b.trans (scale t L)⟩

end Orient.Evo
