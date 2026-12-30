import Order.GasEnergyMixed
import Orient.Rec.Period

noncomputable section
open LJ Finset Function
open scoped Classical ContDiff
namespace Orient.Evo.Gas
open Thin

variable {k r : ℕ} {q : Option Period} {x : Args k} {f : Plane → ℝ}

def weight (q : Option Period) (u v : Plane) := ((1+sepDist q u v)^6)⁻¹

lemma weight_nn (q : Option Period) (u v : Plane) : 0 ≤ weight q u v :=
  inv_nonneg.mpr (Even.pow_nonneg (by decide : Even 6) _)

lemma weight_sym (q : Option Period) (u v : Plane) : weight q u v = weight q v u := by
  cases q with
  | none => simp only [weight,sepDist,norm_sub_rev u v]
  | some p => exact K6_symm p u v

@[simp] lemma weight_self (q : Option Period) (u : Plane) : weight q u u = 1 := by
  cases q with
  | none => simp [weight,sepDist]
  | some p => simp [weight]

lemma tree_nn (q : Option Period) (x : Args k) (o : Fin r → Op k) : 0 ≤ tree q x o := by
  refine sum_nonneg fun f _ => ?_
  split
  · refine prod_nonneg fun i _ => ?_
    split
    · exact zero_le_one
    exact weight_nn _ _ _
  exact le_rfl

-- Copies of a label point to its representative. The only edge with
-- possibly nonzero length is from the second representative to the root.
lemma tree_edge (q : Option Period) (x : Args k) (o : Fin r → Op k)
    (a b : Fin r) (ha : a.val = 0)
    (h : ∀ i, (o i).1 = (o a).1 ∨ (o i).1 = (o b).1) :
    weight q (x (o b).1) (x (o a).1) ≤ tree q x o := by
  let P (i : Fin r) := i = b ∨ (o i).1 = (o a).1
  let g := fun i => if P i then a else b
  have ga : g a = a := by simp [g,P]
  have gb : g b = a := by simp [g,P]
  have hg (i : Fin r) : (i.val = 0 → g i = i) ∧ (g^[r] i).val = 0 := by
    have first : i.val = 0 → i = a := fun hi => Fin.ext (hi.trans ha.symm)
    refine ⟨fun hi => by rw [first hi,ga],?_⟩
    by_cases hr : 2 ≤ r
    · have e : g (g i) = a := by
        by_cases t : P i
        · rw [show g i = a from ite_eq_left t,ga]
        rw [show g i = b from ite_eq_right t,gb]
      refine (congrArg (fun n => (g^[n] i).val) (show r = r-2+1+1 by omega)).trans ?_
      rw [iterate_succ_apply,iterate_succ_apply,e,iterate_fixed ga,ha]
    have := Fin.isLt (g^[r] i)
    omega
  unfold tree
  refine le_trans ?_ (single_le_sum (f := fun f : Fin r → Fin r =>
    if (∀ i, (i.val = 0 → f i = i) ∧ (f^[r] i).val = 0) then
      ∏ i, if i.val = 0 then (1:ℝ) else weight q (x (o i).1) (x (o (f i)).1)
    else 0) ?_ (mem_univ g))
  · rw [ite_eq_left hg,prod_eq_single_of_mem b (mem_univ b),gb]
    · split
      next hb =>
        rw [show b = a from Fin.ext (hb.trans ha.symm),weight_self]
      exact le_rfl
    intro i _ hi
    split
    · rfl
    have e : (o i).1 = (o (g i)).1 := by
      rcases h i with e|e
      · simp [g,P,e]
      by_cases t : (o i).1 = (o a).1
      · rw [show g i = a from ite_eq_left (Or.inr t : P i),t]
      rw [show g i = b from ite_eq_right (by simp [P,hi,t] : ¬P i),e]
    rw [e,weight_self]
  intro f _
  split
  · refine prod_nonneg fun i _ => ?_
    split
    · exact zero_le_one
    exact weight_nn _ _ _
  exact le_rfl

def covers (l : List (Op k)) (a b : Fin k) := ∀ o ∈ l, o.1 = a ∨ o.1 = b

-- The factor 1/2 cancels the two orientations. Keeping the diagonal
-- in both rows only enlarges the upper bound.
lemma row_bound (hf : ContDiff ℝ ∞ f) (l : List (Op k)) (x : Args k)
    (u : Op k) (hu : u ∈ l) (W : Fin k → ℝ) (hW : ∀ i, 0 ≤ W i)
    (b : ∀ i, covers l u.1 i → ∀ n ≤ l.length,
      ‖iteratedFDeriv ℝ n f (x u.1-x i)‖ ≤ W i ∧
      ‖iteratedFDeriv ℝ n f (x i-x u.1)‖ ≤ W i) :
    |mixed l (total f) x univ| ≤ ∑ i, W i := by
  let M := fun i j => mixed l (cell f i j) x univ
  let D := fun i j => if i = u.1 then W j else 0
  have pos (i j) : 0 ≤ D i j := by unfold D; split <;> simp [hW]
  have aux (i j) : |M i j| ≤ D i j + D j i := by
    by_cases e : M i j = 0
    · rw [e,abs_zero]
      exact add_nonneg (pos _ _) (pos _ _)
    have h := cell_support hf e
    rcases h u hu with hi|hj
    · subst i
      refine le_trans ?_ (le_add_of_nonneg_right (pos _ _))
      rw [show D u.1 j = W j from ite_eq_left rfl]
      exact cell_bound hf _ _ _ _ fun n hn => (b j h n hn).1
    subst j
    refine le_trans ?_ (le_add_of_nonneg_left (pos _ _))
    rw [show D u.1 i = W i from ite_eq_left rfl]
    exact cell_bound hf _ _ _ _ fun n hn => (b i (fun o ho => (h o ho).symm) n hn).2
  have de : ∑ i, ∑ j, D i j = ∑ j, W j := by rw [sum_comm]; simp [D]
  rw [mixed_total hf,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => aux i j)).trans ?_)
  simp only [sum_add_distrib]
  rw [de,sum_comm,de,mul_two]

lemma tree_bound (hf : ContDiff ℝ ∞ f) {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (row : ∀ a, ∑ i, weight q (x i) (x a) ≤ B)
    (b : ∀ i j, ∀ n ≤ r, ‖iteratedFDeriv ℝ n f (x i-x j)‖ ≤ A * weight q (x i) (x j))
    (o : Fin r → Op k) (hr : 1 ≤ r) :
    |mixed (List.ofFn o) (total f) x univ| ≤ A * B * tree q x o := by
  let a : Fin r := ⟨0,hr⟩
  let W (i : Fin k) := if covers (List.ofFn o) (o a).1 i then
    A * weight q (x i) (x (o a).1) else 0
  have nn (i) : 0 ≤ W i := by
    unfold W
    split
    · exact mul_nonneg hA (weight_nn _ _ _)
    exact le_rfl
  have mem (i) : o i ∈ List.ofFn o := List.mem_ofFn.mpr ⟨i,rfl⟩
  refine (row_bound hf _ x (o a) (mem a) W nn ?_).trans ?_
  · intro i hi n hn
    rw [List.length_ofFn] at hn
    unfold W
    rw [ite_eq_left hi]
    exact ⟨(b _ _ _ hn).trans_eq (by rw [weight_sym]),b _ _ _ hn⟩
  by_cases h : ∀ i, (o i).1 = (o a).1
  · have t := tree_edge q x o a a rfl fun i => Or.inl (h i)
    rw [weight_self] at t
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hA (zero_le_one.trans hB)) t)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (row (o a).1) hA)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold W
    split
    · exact le_rfl
    exact mul_nonneg hA (weight_nn _ _ _)
  push Not at h
  obtain ⟨c,hc⟩ := h
  rw [sum_eq_single_of_mem (o c).1 (mem_univ _)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hB) (tree_nn _ _ _))
    unfold W
    split
    next h => exact mul_le_mul_of_nonneg_left (tree_edge q x o a c rfl fun i => h _ (mem i)) hA
    exact mul_nonneg hA (tree_nn _ _ _)
  intro i _ hi
  exact ite_eq_right (fun h => hi ((h _ (mem c)).resolve_left hc).symm)

end Orient.Evo.Gas
