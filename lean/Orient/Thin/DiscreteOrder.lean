import Orient.Thin.Ranks
import Orient.Thin.Kirkwood

/-! The integrated order factor as a limit of products of bounded local
functions of independent ranks. Both retained and rejected labels have
their own ranks; only the retained ranks may be shared. -/
noncomputable section
open Finset Filter Topology LJ
open scoped Classical BigOperators
namespace Orient.Thin.Cluster

variable {ι α : Type*} [DecidableEq ι] [LinearOrder α]
  {k : ℕ} {p : Period} {η : ℝ} {x : Args k} {y : ι → Plane}
  {A : Finset (Fin k)} {B : Finset ι} {U : Finset (Fin k ⊕ ι → α)}

def rejectAt (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane)
    (A : Finset (Fin k)) (i : ι) (t : Fin k ⊕ ι → α) :=
  1 - ∏ j ∈ A, if t (.inl j) < t (.inr i) then edge η p (x j) (y i) else 1

def rankProduct (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane)
    (A : Finset (Fin k)) (B : Finset ι) (t : Fin k ⊕ ι → α) :=
  ∏ i ∈ B, rejectAt η p x y A i t

omit [DecidableEq ι] in
lemma rank_bounds (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane)
    (A : Finset (Fin k)) (i : ι) (t : Fin k ⊕ ι → α) :
    0 ≤ rejectAt η p x y A i t ∧ rejectAt η p x y A i t ≤ 1 := by
  have h (j : Fin k) : 0 ≤ if t (.inl j) < t (.inr i) then edge η p (x j) (y i) else 1 := by
    split
    · exact (step_bounds _).1
    · exact zero_le_one
  refine ⟨sub_nonneg.mpr (prod_le_one₀ (fun i _ => h i) ?_),
    sub_le_self _ (prod_nonneg fun i _ => h i)⟩
  intro j _
  split
  · exact (step_bounds _).2
  · exact le_rfl

omit [DecidableEq ι] in
lemma left_last (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane) {j : Fin k} (hj : j ∈ A)
    {t : Fin k ⊕ ι → α} (ht : t ∈ lastRank (A.disjSum B) U (.inl j)) :
    rankProduct η p x y A B t = rankProduct η p x y (A.erase j) B t := by
  refine prod_congr rfl fun i hi => ?_
  have h := (last_mem.mp ht).2 (.inr i) (inr_mem_disjSum.mpr hi)
  rw [rejectAt,rejectAt,← mul_prod_erase _ _ hj,ite_eq_right (not_lt.mpr h),one_mul]

lemma right_last (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane) {i : ι} (hi : i ∈ B)
    {t : Fin k ⊕ ι → α} (ht : t ∈ lastRank (A.disjSum B) U (.inr i))
    (hinj : Function.Injective t) :
    rankProduct η p x y A B t =
      (1-keep η p A (y i) x) * rankProduct η p x y A (B.erase i) t := by
  rw [rankProduct,← mul_prod_erase _ _ hi]
  refine congrArg (· * _) (congrArg (1 - ·) (prod_congr rfl fun j hj => ?_))
  have h := (last_mem.mp ht).2 (.inl j) (inl_mem_disjSum.mpr hj)
  exact ite_eq_left (h.lt_of_ne (fun he => Sum.inl_ne_inr (hinj he)))

lemma rank_sum (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane)
    (hy : Function.Injective y) (hu : Exchangeable (A.disjSum B) U) :
    (∑ t ∈ U, rankProduct η p x y A B t) =
      U.card * ordered η p (A.card+B.card) A (B.image y) x := by
  generalize hn : A.card + B.card = n
  induction n generalizing A B U with
  | zero =>
    have hb : B = ∅ := card_eq_zero.mp (by omega)
    simp [hb,rankProduct,ordered]
  | succ n ih =>
    have hc : (A.disjSum B).card = n+1 := (card_disjSum _ _).trans hn
    have hs : (A.disjSum B).Nonempty := card_pos.mp (by omega)
    let l := (U.card : ℝ) / (n+1)
    have he (j) (hj : j ∈ A.disjSum B) : ((lastRank (A.disjSum B) U j).card : ℝ) = l := by
      rw [hu.last_size hj,hc,Nat.cast_add,Nat.cast_one]
    rw [hu.last_sum hs,sum_disjSum,ordered,sum_image hy.injOn]
    have h1 (j) (hj : j ∈ A) :
        (∑ t ∈ lastRank (A.disjSum B) U (.inl j), rankProduct η p x y A B t) =
          l * ordered η p n (A.erase j) (B.image y) x := by
      have hr := hu.restrict (.inl j)
      have e : (A.disjSum B).erase (.inl j) = (A.erase j).disjSum B := by
        ext a; cases a <;> simp
      rw [e] at hr
      rw [sum_congr rfl (fun _ ht => left_last η p x y hj ht),ih hr,he _ (inl_mem_disjSum.mpr hj)]
      rw [card_erase_of_mem hj]; have := card_pos.mpr ⟨_,hj⟩; omega
    have h2 (i) (hi : i ∈ B) :
        (∑ t ∈ lastRank (A.disjSum B) U (.inr i), rankProduct η p x y A B t) =
          l * ((1-keep η p A (y i) x) * ordered η p n A ((B.image y).erase (y i)) x) := by
      have hr := hu.restrict (.inr i)
      have e : (A.disjSum B).erase (.inr i) = A.disjSum (B.erase i) := by
        ext a; cases a <;> simp
      rw [e] at hr
      rw [sum_congr rfl (fun _ ht => right_last η p x y hi ht (hr.1 _ ht)),← mul_sum,ih hr,
        he _ (inr_mem_disjSum.mpr hi),Finset.image_erase hy,mul_left_comm]
      rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨_,hi⟩; omega
    rw [sum_congr rfl h1,sum_congr rfl h2,← mul_sum,← mul_sum,← mul_add]
    unfold l
    ring

variable [Fintype ι]

theorem rank_limit (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane)
    (hy : Function.Injective y) (A : Finset (Fin k)) (B : Finset ι) :
    Tendsto (fun n : ℕ => 𝔼 t : Fin k ⊕ ι → Fin (n+1), rankProduct η p x y A B t)
      atTop (𝓝 (ordered η p (A.card+B.card) A (B.image y) x)) := by
  refine expect_limit (fun n t => ?_) (fun n => rank_sum _ _ _ _ hy (untied_exchangeable _ _))
  exact ⟨prod_nonneg fun i _ => (rank_bounds η p x y A i t).1,
    prod_le_one₀ (fun i _ => (rank_bounds η p x y A i t).1)
      fun i _ => (rank_bounds η p x y A i t).2⟩

def support (η : ℝ) (p : Period) (x : Args k) (y : ι → Plane) (i : ι) : Set (Fin k ⊕ ι) :=
  {a | match a with | .inl j => d p (x j) (y i) < 2*η | .inr j => j = i}

omit [Fintype ι] [DecidableEq ι] in
lemma rank_reads (hη : 0 < η) (p : Period) (x : Args k) (y : ι → Plane)
    (A : Finset (Fin k)) (i : ι) :
    Reads (support η p x y i) (rejectAt (α := α) η p x y A i) := by
  intro t u he
  refine congrArg (1 - ·) (prod_congr rfl fun j _ => ?_)
  by_cases hj : d p (x j) (y i) < 2*η
  · rw [he (x := .inl j) hj,he (x := .inr i) rfl]
  rw [edge_far hη (not_lt.mp hj),ite_self,ite_self]

end Orient.Thin.Cluster
