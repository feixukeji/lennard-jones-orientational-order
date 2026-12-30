import Order.AcrossHoles

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

variable {b : Record} {p : Period} {y : b.Space} {T M : ℝ}

theorem Shell.jump_sum {S : Shell b} (h : S.valid p y T) (u : b.Space)
    (rows : ∀ i : Fin b.free,
      ((univ.filter fun j : b.Label => sepDist p (b.pos y j) (y i) < 2*T).card:ℝ) ≤ M) :
    (∑ e ∈ S.pairs, ‖jump b e.1 e.2 u‖^2) ≤ 4*M*(∑ i, bill p b y T u i) := by
  let B := bill p b y T u
  let D := ((univ : Finset b.Label) ×ˢ (univ : Finset b.Label)).filter fun e =>
    sepDist p (b.pos y e.2) (b.pos y e.1) < 2*T
  have sub : S.pairs ⊆ D := fun _ he =>
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h.near he⟩
  have nn (i) : 0 ≤ B i := bill_nn p b y T u i
  have row (i : b.Label) :
      (∑ j : b.Label, if sepDist p (b.pos y j) (b.pos y i) < 2*T then B i else 0) ≤ M*B i := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    cases i with
    | inl i => simp [B,bill,value]
    | inr i => exact mul_le_mul_of_nonneg_right (rows i) (nn _)
  have left : ∑ e ∈ D, B e.1 ≤ M * ∑ i, B i := by
    unfold D
    rw [sum_filter,sum_product,mul_sum]
    exact sum_le_sum fun i _ => row i
  have right : ∑ e ∈ D, B e.2 ≤ M * ∑ i, B i := by
    unfold D
    rw [sum_filter,sum_product,sum_comm,mul_sum]
    refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (row i)
    refine sum_congr rfl fun j _ => ?_
    rw [p.sep_symm]
  calc
    _ ≤ ∑ e ∈ S.pairs, (2*B e.2 + 2*B e.1) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hi,hj⟩ := (h e he).2.2
      simp only [B,bill,ite_eq_left hi,ite_eq_left hj]
      exact Mod.sub_sq _ _
    _ ≤ ∑ e ∈ D, (2*B e.2 + 2*B e.1) := by
      refine sum_le_sum_of_subset_of_nonneg sub fun e _ _ => ?_
      exact add_nonneg (mul_nonneg (by norm_num) (nn _)) (mul_nonneg (by norm_num) (nn _))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      change _ ≤ 4*M*(∑ i, B i)
      linarith only [left,right]

end Orient.Vib.Pinned
