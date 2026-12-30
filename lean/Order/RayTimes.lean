import Order.Ray

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned

theorem ray_times {p : Period} {l r : ℝ} {H : ℕ} (hl : 0 < l) (hr : 1 ≤ r)
    (hH : (H:ℝ)*l ≤ p.L) (x z : Plane) :
    (((range H).filter fun k => sepDist p (ray l x k) z < (4*r+2)*l).card:ℝ) ≤ 50*r := by
  let S := (range H).filter fun k => sepDist p (ray l x k) z < (4*r+2)*l
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with empty|ne
  · rw [empty,card_empty,Nat.cast_zero]
    linarith
  let i := S.min' ne
  let j := S.max' ne
  have hi : i ∈ S := S.min'_mem ne
  have hj : j ∈ S := S.max'_mem ne
  have ij : i ≤ j := S.min'_le j hj
  have len : ‖ray l x j - ray l x i‖ = ((j:ℝ)-i)*(l/4) := by
    rw [ray_distance hl,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ij))]
  have short : ‖ray l x j - ray l x i‖ ≤ p.L/4 := by
    have span : (j:ℝ)-i ≤ H := (sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr (mem_range.mp (mem_filter.mp hj).1).le)
    rw [len,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right span hl.le).trans hH)
      (by norm_num)
  have direct (a b : Plane) (h : ‖a-b‖ ≤ p.L/4) : sepDist p a b = ‖a-b‖ := by
    refine le_antisymm (p.sep_le_norm _ _) ?_
    by_contra! close
    obtain ⟨v,hv⟩ := p.sep_approx close
    by_cases eq : v = 0
    · rw [eq,p.shift_zero,add_zero] at hv
      exact (lt_irrefl _ hv)
    have gap := Root.period_gap (p := p) eq
    rw [p.shift_zero,sub_zero] at gap
    have bound := norm_sub_le (a-b+p.shift v) (a-b)
    rw [add_sub_cancel_left] at bound
    linarith only [gap,bound,hv,h,p.pos]
  have triangle := p.sep_triangle (ray l x j) z (ray l x i)
  rw [direct _ _ short,len,p.sep_symm z] at triangle
  have span : (j:ℝ)-i ≤ 32*r+16 := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [triangle,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  have sub : S ⊆ Icc i j := fun k hk => mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [Nat.card_Icc,Nat.cast_sub (by omega : i ≤ j+1),Nat.cast_succ]
  linarith only [span,hr]

end Orient.Vib.Pinned
