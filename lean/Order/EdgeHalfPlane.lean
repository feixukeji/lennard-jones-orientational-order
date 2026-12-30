import Orient.Swap.Polygon

noncomputable section
open LJ LJ.Local Real
open scoped RealInnerProductSpace
namespace Orient.Rec

lemma edge_half_plane {a b u v : Plane} {l : ℝ} (hl : 0 < l)
    (ha : l ≤ ‖a‖) (hb : l ≤ ‖b‖) (step : ‖a-b‖ ≤ l)
    (hu : ‖u-a‖ ≤ 0.6*‖a‖) (hv : ‖v-b‖ ≤ 0.6*‖b‖) :
    0 < ‖a+b‖ ∧ 0 < ⟪a+b,a⟫ ∧ 0 < ⟪a+b,b⟫ ∧
      0 < ⟪a+b,u⟫ ∧ 0 < ⟪a+b,v⟫ := by
  have dot : ‖a‖*‖b‖/2 ≤ ⟪a,b⟫ := by
    have dist := pow_le_pow_left₀ (norm_nonneg _) step 2
    rw [norm_sub_sq_real] at dist
    linarith only [dist,sq_nonneg (‖a‖-‖b‖),mul_le_mul ha hb hl.le (norm_nonneg a)]
  have side (x y z : Plane) (hx : l ≤ ‖x‖) (hxy : ‖x-y‖ ≤ l)
      (align : ‖x‖*‖y‖/2 ≤ ⟪x,y⟫) (hz : ‖z-x‖ ≤ 0.6*‖x‖) :
      0 < ⟪x+y,x⟫ ∧ 0 < ⟪x+y,z⟫ := by
    have xp := hl.trans_le hx
    have size : ‖y‖ ≤ 2*‖x‖ := by
      rw [norm_sub_rev] at hxy
      linarith only [norm_le_norm_sub_add y x,hxy,hx]
    have proj : (‖x‖+‖y‖)*‖x‖*2/3 ≤ ⟪x+y,x⟫ := by
      rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm x y]
      linarith only [align,mul_le_mul_of_nonneg_right size xp.le]
    have err := (abs_real_inner_le_norm (x+y) (z-x)).trans
      (mul_le_mul (norm_add_le x y) hz (norm_nonneg _) (by positivity))
    rw [inner_sub_right] at err
    have pos : 0 < (‖x‖+‖y‖)*‖x‖ := by positivity
    exact ⟨lt_of_lt_of_le (by positivity) proj,by linarith only [proj,pos,(abs_le.mp err).1]⟩
  obtain ⟨pa,pu⟩ := side a b u ha step dot hu
  have other := side b a v hb (by rwa [norm_sub_rev])
    (by rwa [real_inner_comm a b,mul_comm ‖b‖]) hv
  rw [add_comm b a] at other
  refine ⟨norm_pos_iff.mpr ?_,pa,other.1,pu,other.2⟩
  intro eq
  rw [eq,inner_zero_left] at pa
  exact lt_irrefl _ pa

end Orient.Rec
