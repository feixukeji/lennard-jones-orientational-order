import Order.FlowTreeTerms

/-! Moving the first vertex changes only edges whose parent is the root.
The nearest child can pay for the integral of the original position. -/
noncomputable section
open LJ Finset
open scoped Classical ENNReal
namespace Orient.Evo.FlowTree
open Thin Thin.Cluster

variable {p : Period} {L : List Plane} {z y : Plane}
  {f : Fin (L.length+1) → Fin (L.length+1)}

def loss : ℝ := 64^8
lemma loss_one : 1 ≤ loss := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64)
lemma loss_pos : 0 < loss := one_pos.trans_le loss_one

private lemma shift_edge {a : Plane} (h : d p z y ≤ d p z a) :
    K6 p a z ≤ 64 * K6 p a y := by
  rw [K6_symm p a z,K6_symm p a y]
  have e := redirect h
  rw [Thin.Cluster.bond,Thin.Cluster.bond,← ENNReal.ofReal_ofNat 64,
    ← ENNReal.ofReal_mul (by norm_num)] at e
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (K6_pos _ _ _).le)).mp e

private def edge (L : List Plane) (p : Period) (f : Fin (L.length+1) → Fin (L.length+1))
    (z : Plane) (i : Fin (L.length+1)) :=
  K6 p (atIndex L z i) (atIndex L z (f i))

private lemma compare_edges (hL : L.length ≤ 7) (hf : f ∈ parents (L.length+1))
    (h : ∀ i, i ≠ 0 → f i = 0 → d p z y ≤ d p z (atIndex L z i))
    (T : Finset (Fin (L.length+1))) :
    ∏ i ∈ T, edge L p f z i ≤ loss * ∏ i ∈ T, edge L p f y i := by
  have b (i) : edge L p f z i ≤ 64 * edge L p f y i := by
    unfold edge
    by_cases hi : i = 0
    · subst i
      rw [(valid hf 0).1 rfl,self,self]
      norm_num
    by_cases e : f i = 0
    · rw [e,at_zero,at_zero,(at_ne hi y z).1]
      exact shift_edge (h i hi e)
    rw [(at_ne hi y z).1,(at_ne e y z).1]
    exact le_mul_of_one_le_left (K6_pos _ _ _).le (by norm_num)
  have size : T.card ≤ 8 := (card_le_univ T).trans (by rw [Fintype.card_fin]; omega)
  refine (prod_le_prod₀ (s := T) (fun _ _ => (K6_pos _ _ _).le) (fun i _ => b i)).trans ?_
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) size)
    (prod_nonneg fun _ _ => (K6_pos _ _ _).le)

lemma move_root (hL : L.length ≤ 7)
    (far : ∀ x ∈ L, 2*sepDist p y z ≤ sepDist p x z) :
    flowTree p (y::L) ≤ loss * flowTree p (z::L) := by
  rw [expansion,expansion,mul_sum]
  refine sum_le_sum fun f hf => ?_
  refine compare_edges (p := p) (z := y) (y := z) hL hf ?_ univ
  intro i hi _
  let x := atIndex L y i
  have hs : 2*d p y z ≤ d p x z := far x (at_ne hi y z).2
  have ht := d_triangle p x y z
  rw [d_symm p x y] at ht
  change d p y z ≤ d p y x
  linarith

private lemma child (hL : 1 ≤ L.length) (hf : f ∈ parents (L.length+1)) :
    ∃ i, i ≠ 0 ∧ f i = 0 := by
  let B := (univ : Finset (Fin (L.length+1))).erase 0
  have h : B.Nonempty := by
    refine ⟨⟨1,by omega⟩,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    exact fun e => absurd (congrArg Fin.val e) (by simp)
  obtain ⟨i,hi,hn⟩ := exits hf (a := 0) rfl B (Finset.Subset.refl _) h
  exact ⟨i,(mem_erase.mp hi).1,by simpa [B] using hn⟩

lemma eliminate_edge (p : Period) (z : Plane)
    (lo : 1 ≤ L.length) (hi : L.length ≤ 7) (hf : f ∈ parents (L.length+1)) :
    ∃ y ∈ L, term p (atIndex L z) f ≤
      K6 p y z * (loss * term p (atIndex L y) f) := by
  let D := univ.filter fun i => i ≠ 0 ∧ f i = 0
  have hd : D.Nonempty := by
    obtain ⟨i,h⟩ := child lo hf
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨i,hiD,minimal⟩ := D.exists_min_image (fun i => d p z (atIndex L z i)) hd
  obtain ⟨ne,eq⟩ := (mem_filter.mp hiD).2
  let y := atIndex L z i
  have b := compare_edges (p := p) (z := z) (y := y) hi hf
    (fun j hj h => minimal j (mem_filter.mpr ⟨mem_univ _,hj,h⟩)) (univ.erase i)
  have old : edge L p f z i = K6 p y z := by rw [edge,eq,at_zero]
  have new : edge L p f y i = 1 := by rw [edge,eq,at_zero,(at_ne ne y z).1]; exact self p y
  refine ⟨y,(at_ne ne z y).2,?_⟩
  change ∏ j, edge L p f z j ≤ K6 p y z * (loss * ∏ j, edge L p f y j)
  rw [← mul_prod_erase _ (edge L p f z) (mem_univ i),
    ← mul_prod_erase _ (edge L p f y) (mem_univ i),old,new,one_mul]
  exact mul_le_mul_of_nonneg_left b (K6_pos _ _ _).le

end Orient.Evo.FlowTree
