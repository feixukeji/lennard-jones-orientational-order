import Order.MarkWeights
import Order.ForestSum
import Order.PlaneRow

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib

private abbrev branches (r : ℕ) := univ.erase (0 : Fin (r+2))

private def treeShapes (r : ℕ) :=
  (univ : Finset (Fin (r+2) → Fin (r+2))).filter fun f =>
    ∀ i, (i.val = 0 → f i = i) ∧ (f^[r+2] i).val = 0

private def edgeScale (r : ℕ) : ℝ := (8 * (((r+1 : ℕ) : ℝ) + 1))^6

variable {r : ℕ} {A : Type} [Fintype A]

private def edgeWeight (x : Fin (r+2) → Plane) (f : Fin (r+2) → Fin (r+2)) (i : Fin (r+2)) :=
  ((1+‖x i-x (f i)‖)^6)⁻¹

private lemma tree_expansion (x : Fin (r+2) → Plane) :
    markWeight x = ∑ f ∈ treeShapes r, ∏ i ∈ branches r, edgeWeight x f i := by
  rw [markWeight, ← sum_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ (0 : Fin (r+2))), Fin.val_zero, ite_eq_left rfl, one_mul]
  refine prod_congr rfl fun i hi => ?_
  exact ite_eq_right (fun h => (mem_erase.mp hi).1 (Fin.ext h))

private lemma tree_exit {f : Fin (r+2) → Fin (r+2)} (hf : f ∈ treeShapes r) :
    Thin.Cluster.Exit f (branches r) := by
  intro S sub ne
  obtain ⟨i,hi⟩ := ne
  by_contra! closed
  have stay (n : ℕ) : f^[n] i ∈ S := by
    induction n with
    | zero => exact hi
    | succ n ih => rw [Function.iterate_succ_apply']; exact closed _ ih
  exact (mem_erase.mp (sub (stay (r+2)))).1 (Fin.ext ((mem_filter.mp hf).2 i).2)

-- The extra coordinate at zero carries a free label, but its position is fixed.
private lemma sum_free_root {n : ℕ} (F : (Fin n → A) → ℝ) :
    (Fintype.card A : ℝ) * (∑ x, F x) = ∑ x : Fin (n+1) → A, F (x ∘ Fin.succ) := by
  have e := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))
    (fun x => F (x ∘ Fin.succ))
  rw [Fintype.sum_prod_type] at e
  change (∑ a : A, ∑ x : Fin n → A, F ((Fin.cons a x : Fin (n+1) → A) ∘ Fin.succ)) = _ at e
  simpa only [Fin.cons_comp_succ, sum_const, card_univ, nsmul_eq_mul] using e

private lemma cut_sum [Nonempty A] (z : A → Plane) {L : ℝ} (hl : 0 ≤ L)
    (row : ∀ y : Plane, (∑ a, ((1+‖z a-y‖)^6)⁻¹) ≤ L)
    {f : Fin (r+2) → Fin (r+2)} (hf : f ∈ treeShapes r) {i} (hi : i ∈ branches r) :
    (∑ x : Fin (r+1) → A, ∏ j ∈ (branches r).erase i,
      edgeWeight (Fin.cons (0 : Plane) (z ∘ x)) f j) ≤ Fintype.card A * L^r := by
  let pos (j : Fin (r+2)) (a : A) := if j = 0 then (0 : Plane) else z a
  let K := fun j a b => ((1+‖pos j a-pos (f j) b‖)^6)⁻¹
  have rows (j) (m : j ∈ (branches r).erase i) (b) : ∑ a, K j a b ≤ L := by
    have ne := (mem_erase.mp (mem_erase.mp m).2).1
    simpa only [K, pos, ite_eq_right ne] using row (pos (f j) b)
  have exit : Thin.Cluster.Exit f ((branches r).erase i) :=
    fun S sub => tree_exit hf S (sub.trans (erase_subset _ _))
  have bound := forest_sum f _ exit K (fun _ _ _ => by unfold K; positivity) L hl rows
  have card : ((branches r).erase i).card = r := by
    rw [card_erase_of_mem hi, branches, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    omega
  rw [card, Fintype.card_fin, show r+2-r = 2 by omega] at bound
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card A : ℝ))
  rw [sum_free_root, ← mul_assoc, ← pow_two]
  refine le_trans (le_of_eq ?_) bound
  refine sum_congr rfl fun x _ => ?_
  have eq (j : Fin (r+2)) :
      (Fin.cons (0 : Plane) (z ∘ (x ∘ Fin.succ)) : Fin (r+2) → Plane) j = pos j (x j) := by
    cases j using Fin.cases <;> simp [pos]
  exact prod_congr rfl fun j _ => by rw [edgeWeight, eq, eq]

private lemma cheap_edge (x : Fin (r+1) → Plane) {f : Fin (r+2) → Fin (r+2)}
    (hf : f ∈ treeShapes r) {t : ℝ} (ht : 0 < t) (far : t ≤ 4*(1+‖x 0‖)) :
    ∃ i ∈ branches r, edgeWeight (Fin.cons (0 : Plane) x) f i ≤ edgeScale r * (t^6)⁻¹ := by
  have scale : (((t/8) / (((r+1 : ℕ) : ℝ) + 1))^6)⁻¹ = edgeScale r * (t^6)⁻¹ := by
    rw [div_div, div_pow, inv_div, div_eq_mul_inv]
    rfl
  rw [← scale]
  by_cases small : t ≤ 8
  · refine ⟨(0 : Fin (r+1)).succ, mem_erase.mpr ⟨Fin.succ_ne_zero _,mem_univ _⟩,
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 6)⟩
    refine le_trans ((div_le_one (by positivity)).mpr ?_) (le_add_of_nonneg_right (norm_nonneg _))
    linarith [Nat.cast_nonneg (α := ℝ) (r+1)]
  apply mark_edge (r := r+1) (Fin.cons (0 : Plane) x) f (mem_filter.mp hf).2
    (by positivity : 0 < t/8)
  refine ⟨(0 : Fin (r+1)).succ, ?_⟩
  rw [Fin.cons_zero, Fin.cons_succ, sub_zero]
  linarith

private lemma remove_edge (x : Fin (r+1) → Plane) {t : ℝ} (ht : 0 < t) :
    (if t ≤ 4*(1+‖x 0‖) then anchored x else 0) ≤
      edgeScale r * (t^6)⁻¹ * ∑ f ∈ treeShapes r, ∑ i ∈ branches r,
        ∏ j ∈ (branches r).erase i, edgeWeight (Fin.cons (0 : Plane) x) f j := by
  have nn (f : Fin (r+2) → Fin (r+2)) (i : Fin (r+2)) :
      0 ≤ ∏ j ∈ (branches r).erase i, edgeWeight (Fin.cons (0 : Plane) x) f j :=
    prod_nonneg fun _ _ => by unfold edgeWeight; positivity
  have hp : 0 ≤ edgeScale r * (t^6)⁻¹ := by unfold edgeScale; positivity
  split
  next far =>
    rw [anchored, tree_expansion, mul_sum]
    refine sum_le_sum fun f hf => ?_
    obtain ⟨i, hi, small⟩ := cheap_edge x hf ht far
    rw [← mul_prod_erase _ _ hi]
    exact mul_le_mul small (single_le_sum (fun j _ => nn f j) hi) (nn f i) hp
  · exact mul_nonneg hp (sum_nonneg fun f _ => sum_nonneg fun i _ => nn f i)

theorem tree_tail {η : ℝ} (h : 0 < η) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A : Type} [Fintype A] (z : A → Plane),
      (∀ i j, i ≠ j → η < ‖z i-z j‖) → ∀ t : ℝ, 0 < t →
        (∑ x : Fin (r+1) → A, if t ≤ 4*(1+‖z (x 0)‖) then
          anchored (z ∘ x) else 0) ≤ C*Fintype.card A*(t^6)⁻¹ := by
  obtain ⟨L,hL,row⟩ := plane_row h
  let D := edgeScale r * (treeShapes r).card * (branches r).card * L^r
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro A _ z sep t ht
  rcases isEmpty_or_nonempty A with empty | nonempty
  · simp
  refine le_trans (sum_le_sum fun x _ => remove_edge (z ∘ x) ht) ?_
  rw [← mul_sum, sum_comm]
  have b (f) (hf : f ∈ treeShapes r) :
      (∑ x : Fin (r+1) → A, ∑ i ∈ branches r, ∏ j ∈ (branches r).erase i,
        edgeWeight (Fin.cons (0 : Plane) (z ∘ x)) f j) ≤
        (branches r).card * (Fintype.card A * L^r) := by
    rw [sum_comm]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum fun i hi => cut_sum z (zero_le_one.trans hL) (row z sep) hf hi)
  have total := sum_le_sum b
  rw [sum_const, nsmul_eq_mul] at total
  refine (mul_le_mul_of_nonneg_left total (by unfold edgeScale; positivity :
    0 ≤ edgeScale r * (t^6)⁻¹)).trans ?_
  calc
    _ = D * Fintype.card A * (t^6)⁻¹ := by unfold D; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Orient.Vib
