import Order.ForwardMean

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B : Cell}

private lemma touching_meet (R : Ready r j) (q : Q ∈ vertices r j p X)
    (b : B ∈ vertices r j p X) (h : touching p Q B) :
    ∃ c, meets p Q c ∧ meets p B c := by
  have close : gauge p (liftAt p (ctr p Q) (ctr p B) - ctr p Q) ≤
      (width p Q + width p B)/2 := by
    rcases h with ⟨u,v⟩ | ⟨v,u⟩ <;> exact max_le u.le v.le
  obtain ⟨z,u,v,mu,mv,_⟩ := contact_positions (vertex_reg q).1 (vertex_reg b).1 close
  have a := tile_meets R p X z u
  have d := tile_meets R p X z v
  unfold tileAt at a d
  rw [owner_eq R.factor (vertex_reg q).1 mu] at a
  rw [owner_eq R.factor (vertex_reg b).1 mv] at d
  exact ⟨_,a,d⟩

private lemma corner_drawn (R : Ready r j) (hx : r.admissible j p X)
    (pr : Predictions r j p X) (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    {c x : Plane} (u : meets p Q c) (mx : x ∈ support p X) (d : ‖x-c‖ ≤ 3*r.spacing j) :
    ‖triPoint 1 (liftLabel r j p X Q x) - drawn r j p X Q‖ ≤ 1.04*side (r.a.M j) Q := by
  let y := liftAt p (ctr p Q) x
  have hl := spacing_pos hx
  have scale : side (r.a.M j) Q * r.spacing j = width p Q := side_eq hx.1 Q
  obtain ⟨i,e⟩ := lift_period p (ctr p Q) c
  have t := gauge_tri p (x+p.shift i) (c+p.shift i) (ctr p Q)
  rw [add_sub_add_right_eq_sub, ← e] at t
  have g := (nearest p x (ctr p Q) i).trans (t.trans (add_le_add (gauge_bound p _) u))
  have dist : ‖y-ctr p Q‖ ≤ width p Q + 8*r.spacing j :=
    (norm_gauge p _).trans (by linarith only [g,d])
  have norm : ‖(r.spacing j)⁻¹ • (y-ctr p Q)‖ ≤ 1.01*side (r.a.M j) Q := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, inv_mul_le_iff₀ hl]
    linarith only [dist,scale,vertex_width R hx q,hl]
  have m : y ∈ localSet p Q (support p X) :=
    inner_local (meet_near R hx q u d) (lift_support mx _)
  have h := (norm_le_norm_sub_add _ _).trans (add_le_add (image_close pr q m) norm)
  rw [predictedOffset, LinearIsometryEquiv.norm_map] at h
  have pos : 0 ≤ side (r.a.M j) Q := by unfold side; positivity
  exact h.trans (by linarith only [pos,mul_le_mul_of_nonneg_right hs pos])

-- The error in a relative position consists of the two prediction errors.
private lemma chart_step (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    {x y : Plane} (mx : x ∈ localSet p Q (support p X)) (my : y ∈ localSet p Q (support p X))
    (h : ‖triPoint 1 (Code.atlas r j p Q X y) - triPoint 1 (Code.atlas r j p Q X x)‖ ≤
      0.04*side (r.a.M j) Q) : ‖y-x‖ ≤ 0.06*width p Q := by
  let u := side (r.a.M j) Q
  let F := predictedOffset r.a u (prediction r j p Q X)
  have d : dist (F (Code.atlas r j p Q X y)) (F (Code.atlas r j p Q X x)) ≤ 0.04*u := by
    simpa only [dist_eq_norm, F, predictedOffset, ← map_sub, sub_sub_sub_cancel_right,
      LinearIsometryEquiv.norm_map] using h
  have hy := image_close pr q my
  have hx' := image_close pr q mx
  rw [← dist_eq_norm] at hy hx'
  have e := (dist_triangle4_left _ _ _ _).trans (add_le_add d (add_le_add hy hx'))
  have hl := spacing_pos hx
  rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hl).le] at e
  have pos : 0 ≤ u := by unfold u side; positivity
  have bound : (r.spacing j)⁻¹ * ‖y-x‖ ≤ 0.06*u := by
    apply e.trans
    change 0.04*u + (10*prec r.a*u + 10*prec r.a*u) ≤ 0.06*u
    linarith only [mul_le_mul_of_nonneg_right hs pos]
  have scale : u * r.spacing j = width p Q := side_eq hx.1 Q
  linarith only [(inv_mul_le_iff₀ hl).mp bound, scale]

private lemma parent_value (pr : Predictions r j p X) (q : Q ∈ vertices r j p X)
    (nr : Q ≠ Code.root (vertices r j p X) p Q) (eq : B = parent (vertices r j p X) p Q)
    (wide : width p Q ≤ 2*width p B) {x y : Plane} (innerB : inner p B (x + offset p Q B))
    (my : y ∈ localSet p Q (support p X)) (d : ‖y-x‖ ≤ 0.06*width p Q) :
    forward r j p B X (Code.atlas r j p Q X y) = y + offset p Q B := by
  have b : B ∈ vertices r j p X := eq.symm ▸ (parent_step q nr).1.2.1
  have m : y + offset p Q B ∈ localSet p B (support p X) := by
    have t := gauge_tri p (y+offset p Q B) (x+offset p Q B) (ctr p B)
    rw [add_sub_add_right_eq_sub] at t
    refine ⟨plus_period my.1 Q B, t.trans ((add_le_add (gauge_bound p _) innerB).trans ?_)⟩
    rw [mul_div_assoc]
    change 4/3 * ‖y-x‖ + 2*width p B ≤ 3*width p B
    linarith only [d,wide,width_pos p B]
  apply forward_value pr b m
  subst B
  unfold Code.atlas
  exact ((pr.1 Q q nr).2 y ⟨my,m⟩).symm

private lemma patch_grad {P T : Patch} {v : Lattice} {s : ℕ} {d : Plane}
    (h : ∀ w ∈ ball (4*s), T (v+w) = P (v+w) + d) : grad P s v = grad T s v := by
  have e := grad_shift (X := fun w => T (v+w)) (Y := fun w => P (v+w)) (z := d) (s := s)
    h (v := 0) (by simp) le_rfl (by simp) le_rfl (by omega : s ≤ 2*s)
  simpa only [grad, Concrete.cell, zero_add, add_assoc] using e.symm

theorem parent_patch (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (nr : Q ≠ Code.root (vertices r j p X) p Q) (eq : B = parent (vertices r j p X) p Q)
    (b : Record) (z : b.Space) :
    let u := side (r.a.M j) Q
    let t := side (r.a.M j) B
    ∃ v : Lattice, ‖triPoint 1 v-drawn r j p X Q‖ ≤ 1.04*u ∧
      ‖triPoint 1 v-drawn r j p X B‖ ≤ 1.04*t ∧
      ∀ s : ℕ, (s:ℝ) ≤ min u t / 100 →
        grad (current r j p X Q b z) s v = grad (current r j p X B b z) s v := by
  intro u t
  have adj : edge (vertices r j p X) p Q B := by rw [eq]; exact (parent_step q nr).1
  have mb := adj.2.1
  obtain ⟨c,hq,hb⟩ : ∃ c, meets p Q c ∧ meets p B c := by
    rcases adj.2.2.2 with h | h
    · exact touching_meet R q mb h
    obtain ⟨c,a,d⟩ := touching_meet R mb q h
    exact ⟨c,d,a⟩
  obtain ⟨x,mx,_,_,dx,_⟩ := vertex_star R hx pr q hq
  let v := liftLabel r j p X Q x
  have same := move_test R hx pr q mb hq hb mx dx
  rw [move_parent R hx pr q hq hb nr eq, act_zero] at same
  have dv : ‖triPoint 1 v - drawn r j p X Q‖ ≤ 1.04*u := corner_drawn R hx pr hs q hq mx dx
  refine ⟨v, dv, ?_, ?_⟩
  · unfold v
    rw [same]
    exact corner_drawn R hx pr hs mb hb mx dx
  have wide : width p Q ≤ 2*width p B := by
    have a := comparable_sides hx (vertex_reg q) (vertex_reg mb).1
      ((meet_distance hb hq).trans (by linarith [width_pos p Q,width_pos p B]))
    have d := mul_le_mul_of_nonneg_right a (spacing_pos hx).le
    rw [mul_assoc, side_eq hx.1, side_eq hx.1] at d
    exact d
  have iq := meet_near R hx q hq dx
  have ib := meet_near R hx mb hb dx
  have align := lift_align hx q mb iq ib
  rw [align] at ib
  have mu := inner_local iq (lift_support mx _)
  intro s sm
  refine patch_grad (d := offset p Q B) ?_
  intro w hw
  have step : ‖triPoint 1 (v+w) - triPoint 1 v‖ ≤ 0.04*u := by
    rw [triPoint_sub, add_sub_cancel_left]
    have h := norm_ev_le_hd w
    unfold ev at h
    rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le,
      show hd w = hex w by unfold hd hex rad; rw [max_assoc]] at h
    have d : (hex w : ℝ) ≤ 4*s := by exact_mod_cast in_ball.mp hw
    linarith only [le_of_mul_le_mul_left h aLJ_pos, d, sm, min_le_left u t]
  have near : ‖triPoint 1 (v+w) - drawn r j p X Q‖ ≤ 1.5*u := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 v) _).trans ?_
    have hu : 0 ≤ u := by unfold u side; positivity
    linarith only [step,dv,hu]
  obtain ⟨my,ey,_⟩ := forward_mem R hx pr hs q near
  have d := chart_step hx pr hs q mu my (by rw [ey]; exact step)
  have e := parent_value pr q nr eq wide ib my d
  rw [ey] at e
  obtain ⟨i,hi⟩ := offset_period p Q B
  simp only [current, Function.comp_apply, e, hi, shift_moved]

end Orient.Rec.Fibre
