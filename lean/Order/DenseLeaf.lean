import Orient.Rec.Fibre.Small

noncomputable section
open LJ LJ.Local Set Metric
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

-- Propagating coverage alone only needs the tolerance bound for `next_site`.
private lemma dense_of_safe {q u : ℝ} {S : Set Plane} {z : Plane}
    (h₀ : 0 ≤ q) (hq : q ≤ 1/1000) (hu : 10 ≤ u)
    (safe : Rigid.Safe q S z u) (hne : (S ∩ closedBall z u).Nonempty) :
    ∀ y ∈ closedBall z u, ∃ x ∈ S, dist y x ≤ 0.62 := by
  obtain ⟨w,hw,hw'⟩ := hne
  refine Rigid.propagate (convex_closedBall _ _) (h := 1/100) (by norm_num) hw'
    ⟨w,hw,by norm_num⟩ ?_
  rintro a ha b _ hab ⟨x,hx,dx⟩
  have good := safe x ⟨hx,mem_closedBall.mpr (by
    linarith [mem_closedBall.mp ha,dist_triangle x a z,dist_comm a x])⟩
  obtain ⟨θ,fit⟩ := Rigid.some_fit h₀ (by linarith) good
  exact Rigid.next_site hq fit b (by linarith [dist_triangle b a x,dist_comm a b])

theorem dense_leaf (R : Ready r j) (hx : r.admissible j p X)
    (m : Q ∈ vertices r j p X) {y : Plane}
    (hy : ‖y - ctr p Q‖ ≤ 2 * width p Q) :
    ∃ x ∈ localSet p Q (support p X), ‖x-y‖ ≤ r.spacing j := by
  obtain ⟨leaf,large,w,hw⟩ := Finset.mem_filter.mp m
  have st := (Finset.mem_filter.mp leaf).2.1.resolve_left large.not_gt
  have hl := spacing_pos hx
  have hs := R.threshold.trans large
  have wide : 10000 * r.spacing j ≤ width p Q := by
    rw [show width p Q = _ from (side_eq hx.1 Q).symm]
    exact mul_le_mul_of_nonneg_right hs hl.le
  let S := (rescale (p.lift (points X)) hl).val
  let c := (r.spacing j)⁻¹ • ctr p Q
  let u := 6 * side (r.a.M j) Q
  have scale : u * r.spacing j = 6 * width p Q := by
    unfold u width
    rw [mul_assoc,side_eq hx.1]
  have safe : Rigid.Safe (r.a.tol j) S c u := by
    rintro _ ⟨⟨x,hx',rfl⟩,hd⟩
    unfold c at hd
    rw [mem_closedBall,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl] at hd
    refine rescale_good hl (regular_good hx st hx' ?_)
    rw [mul_div_assoc]
    change _ ≤ 24 * width p Q
    linarith only [hd,scale]
  have hne : (S ∩ closedBall c u).Nonempty := by
    refine ⟨_,⟨w,hw.1,rfl⟩,mem_closedBall.mpr ?_⟩
    unfold c
    rw [dist_eq_norm,← smul_sub]
    exact local_dist hx hw
  have inside : (r.spacing j)⁻¹ • y ∈ closedBall c u := by
    unfold c
    rw [mem_closedBall,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl]
    linarith only [hy,scale,width_pos p Q]
  have f := R.frozen hx 0
  obtain ⟨_,⟨x,hx',rfl⟩,dx⟩ := dense_of_safe f.lo.le (by linarith [f.hi,f.small])
    (by unfold u; linarith) safe hne _ inside
  rw [dist_comm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl] at dx
  refine ⟨x,⟨hx',(gauge_bound p _).trans ?_⟩,by linarith only [dx,hl]⟩
  rw [mul_div_assoc]
  change _ ≤ 3 * width p Q
  linarith only [norm_sub_le_norm_sub_add_norm_sub x y (ctr p Q),hy,dx,wide,hl]

end Orient.Rec.Fibre
