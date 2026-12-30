import Order.FlowPrice
import Mathlib.Data.List.NodupEquivFin

/-! One integrated majorant for all subwords and all deletion vertices.
Both sums have at most 2^7 terms regardless of the sector dimension. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Thin Swap.Jet

variable {r : Run} {j k : ℕ} {p : Period} {t : ℝ} {z : Plane}
  {x : Args k} {σ : Fin k → Bits} {l a : List (Op k)} {I : Finset (Fin k)}

def deletions {k : ℕ} (l : List (Op k)) : Finset (Fin k) :=
  ((l.filter fun o => o.2.isNone).map Prod.fst).toFinset

def directions (p : Period) {k : ℕ} (x : Args k) (l : List (Op k)) : Swap.Word :=
  l.filterMap fun o => o.2.map fun d => (p.wrap (x o.1),d)

def cover (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane) {k : ℕ} (x : Args k)
    (σ : Fin k → Bits) (l : List (Op k)) (i : Index) (A : Cloud) :=
  ∑ S ∈ (deletions l).powerset, ∑ a ∈ l.sublists.toFinset,
    charge r j p t z (sites p σ x (Finset.univ \ S)) i (directions p x a) A

lemma deletion_mem {m : Fin k} : m ∈ deletions l ↔ (m,none) ∈ l := by
  simp [deletions,List.mem_filter]

lemma legal.distinct (hl : legal l) {m : Fin k} {d : Fin 2}
    (hm : (m,some d) ∈ l) : m ∉ deletions l := by
  intro hd
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (deletion_mem.mp hd)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  have ne : i ≠ j := by rintro rfl; rw [hi] at hj; simp at hj
  exact hl i j ne (by rw [hi,hj]) (by rw [hi])

lemma legal.sub (hl : legal l) (sub : a.Sublist l) : legal a := by
  obtain ⟨f,eq⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  intro i j ne e
  rw [eq,eq] at e
  rw [eq]
  exact hl _ _ (f.injective.ne ne) e

lemma directions_length (p : Period) (x : Args k) (l : List (Op k)) :
    (directions p x l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons o l ih =>
    rcases o with ⟨_,_|_⟩
    · exact ih.trans (Nat.le_succ _)
    exact Nat.succ_le_succ ih

lemma word_allowed (hl : legal l) (sub : a.Sublist l) (hI : Finset.univ \ I ⊆ deletions l)
    (p : Period) (x : Args k) (σ : Fin k → Bits) :
    ∀ o ∈ directions p x a, Allowed (sites p σ x I) o := by
  intro o ho
  obtain ⟨⟨i,_|d⟩,m,e⟩ := List.mem_filterMap.mp ho
  · contradiction
  have hi : i ∈ I := by
    by_contra ne
    exact hl.distinct (sub.subset m) (hI (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ne⟩))
  obtain rfl := Option.some.inj e
  exact ⟨_,Finset.mem_image_of_mem _ hi,rfl⟩

lemma cover_nn (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane) (x : Args k)
    (σ : Fin k → Bits) (l : List (Op k)) (i : Index) (A : Cloud) :
    0 ≤ cover r j p t z x σ l i A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Mass.charge_nonneg ..

lemma charge_le_cover (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane) (x : Args k)
    (σ : Fin k → Bits) (i : Index) (A : Cloud)
    (hI : Finset.univ \ I ⊆ deletions l) (sub : a.Sublist l) :
    charge r j p t z (sites p σ x I) i (directions p x a) A ≤ cover r j p t z x σ l i A := by
  have e : Finset.univ \ (Finset.univ \ I) = I := by ext; simp
  unfold cover
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => Mass.charge_nonneg ..) (Finset.mem_powerset.mpr hI))
  rw [e]
  exact Finset.single_le_sum (fun _ _ => Mass.charge_nonneg ..)
    (List.mem_toFinset.mpr (List.mem_sublists.mpr sub))

def massControl (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane) :=
  ∀ X Y, r.sectorOK j p X → Y ⊆ X →
    ∀ l : Swap.Word, l.length ≤ 7 → (∀ o ∈ l, Allowed Y o) →
    let μ := reference (r.a.topBit j+1) p.domain
    let F := fun i (q : Sample (r.a.topBit j+1)) => charge r j p t z Y i l (cloud q)
    (∀ i, Measurable (F i) ∧ Integrable (F i) μ) ∧
    (∑ i ∈ indices r j X, ∫ q, F i q ∂μ) ≤ Real.exp 2 * r.a.δ j ∧
    (l = [] → (∑ i ∈ indices r j X, ∫ q, F i q ∂μ) =
      (r.incoming j p z t Y [] (r.flow j t)).toReal)

def chargeCount : ℝ := 2^7 * 2^7 * Real.exp 2

lemma chargeCount_pos : 0 < chargeCount := by unfold chargeCount; positivity

theorem cover_bound (b : massControl r j p t z) (dn : 0 ≤ r.a.δ j)
    (hx : x ∈ SectorSpace.domain r p k) (col : SectorSpace.coloured r j σ)
    (hl : legal l) (len : l.length ≤ 7) :
    let μ := reference (r.a.topBit j+1) p.domain
    let G := fun i (q : Sample (r.a.topBit j+1)) => cover r j p t z x σ l i (cloud q)
    (∀ i, Integrable (G i) μ) ∧
    (∑ i ∈ indices r j (sites p σ x Finset.univ), ∫ q, G i q ∂μ) ≤ chargeCount * r.a.δ j := by
  intro μ G
  let X := sites p σ x Finset.univ
  let s := (deletions l).powerset
  let d := l.sublists.toFinset
  let J := indices r j X
  let F (S : Finset (Fin k)) (a : List (Op k)) (i : Index) (q : Sample (r.a.topBit j+1)) :=
    charge r j p t z (sites p σ x (Finset.univ \ S)) i (directions p x a) (cloud q)
  have each (S) (hS : S ∈ s) (a) (ha : a ∈ d) :
      (∀ i, Integrable (F S a i) μ) ∧
      (∑ i ∈ J, ∫ q, F S a i q ∂μ) ≤ Real.exp 2 * r.a.δ j := by
    have sub := List.mem_sublists.mp (List.mem_toFinset.mp ha)
    have m : Finset.univ \ (Finset.univ \ S) ⊆ deletions l := by
      simpa using Finset.mem_powerset.mp hS
    have g := b X _ (sites_ok hx col _) (sites_sub p x σ (Finset.univ \ S))
      (directions p x a) ((directions_length ..).trans (sub.length_le.trans len))
      (word_allowed hl sub m p x σ)
    exact ⟨fun i => (g.1 i).2,g.2.1⟩
  have inner (i) (S) (hS : S ∈ s) : Integrable (fun q => ∑ a ∈ d, F S a i q) μ :=
    integrable_finsetSum d fun a ha => (each S hS a ha).1 i
  refine ⟨fun i => integrable_finsetSum s (inner i),?_⟩
  have eq (i) : (∫ q, G i q ∂μ) = ∑ S ∈ s, ∑ a ∈ d, ∫ q, F S a i q ∂μ := by
    refine (integral_finsetSum s (inner i)).trans ?_
    exact Finset.sum_congr rfl fun S hS =>
      integral_finsetSum d fun a ha => (each S hS a ha).1 i
  have sc : (s.card:ℝ) ≤ 2^7 := by
    have n : (deletions l).card ≤ 7 :=
      (List.toFinset_card_le _).trans (by rw [List.length_map]; exact List.length_filter_le _ _ |>.trans len)
    unfold s
    rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    gcongr
    norm_num
  have dc : (d.card:ℝ) ≤ 2^7 := by
    have e : d.card ≤ 2^l.length := (List.toFinset_card_le _).trans_eq (List.length_sublists _)
    exact_mod_cast e.trans (Nat.pow_le_pow_right (by decide) len)
  simp_rw [eq]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _S ∈ s, ∑ _a ∈ d, Real.exp 2 * r.a.δ j := by
      refine Finset.sum_le_sum fun S hS => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun a ha => (each S hS a ha).2
    _ = s.card * (d.card * (Real.exp 2 * r.a.δ j)) := by simp
    _ ≤ 2^7 * (2^7 * (Real.exp 2 * r.a.δ j)) := by gcongr
    _ = _ := by unfold chargeCount; ring

end Orient.Evo.Flow
