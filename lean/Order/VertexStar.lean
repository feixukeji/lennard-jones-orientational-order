import Order.GridCorner
import Order.MoveLifts

/-! All charts at a common vertex can be tested on the same oriented
edge. This also applies to a vertex in the interior of a larger side. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B C : Cell} {z x y : Plane}

lemma vertex_width (R : Ready r j) (hx : r.admissible j p X)
    (q : Q ∈ vertices r j p X) : 10000*r.spacing j ≤ width p Q := by
  have h := mul_le_mul_of_nonneg_right (R.threshold.trans (vertex_reg q).2) (spacing_pos hx).le
  rwa [side_eq hx.1] at h

lemma lift_period (p : Period) (z x : Plane) : ∃ i, liftAt p z x = x + p.shift i := by
  obtain ⟨i,e⟩ : ∃ i, liftAt p z x = x - p.shift i := ⟨_,rfl⟩
  exact ⟨-i,by rw [p.shift_neg,e,sub_eq_add_neg]⟩

lemma meet_near (R : Ready r j) (hx : r.admissible j p X) (q : Q ∈ vertices r j p X)
    (m : meets p Q z) (d : ‖x-z‖ ≤ 3*r.spacing j) :
    inner p Q (liftAt p (ctr p Q) x) := by
  obtain ⟨i,e⟩ := lift_period p (ctr p Q) z
  have a := nearest p x (ctr p Q) i
  have t := gauge_tri p (x+p.shift i) (z+p.shift i) (ctr p Q)
  rw [add_sub_add_right_eq_sub,← e] at t
  exact a.trans (t.trans ((add_le_add (gauge_bound _ _) m).trans
    (by linarith [vertex_width R hx q,spacing_pos hx])))

lemma vertex_star (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (m : meets p Q z) :
    ∃ x ∈ support p X, ∃ y ∈ support p X, ‖x-z‖ ≤ 3*r.spacing j ∧ ‖y-z‖ ≤ 3*r.spacing j ∧
      hex (liftLabel r j p X Q y - liftLabel r j p X Q x) = 1 := by
  obtain ⟨i,hi⟩ := lift_period p (ctr p Q) z
  have close := (norm_gauge _ _).trans (mul_le_mul_of_nonneg_left m
    (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨x,mx,e⟩ := dense_leaf R hx q (y := liftAt p (ctr p Q) z)
    (by linarith [width_pos p Q])
  have slice := leaf_slice R hx pr (vertex_reg q) mx
  obtain ⟨_,f,_,mf,_⟩ := slice.good _ mx
  let y := f 0
  have n : near (r.spacing j) x y := (mf 0).2
  have t : y ∈ support p X := (mf 0).1
  have a : ‖x-p.shift i-z‖ ≤ 3*r.spacing j := by
    rw [sub_right_comm,sub_sub,← hi]
    linarith [spacing_pos hx]
  have b : ‖y-p.shift i-z‖ ≤ 3*r.spacing j := by
    rw [sub_right_comm,sub_sub,← hi]
    exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by linarith [n.2,spacing_pos hx])
  have atLift (v : Plane) (h : ‖v-p.shift i-z‖ ≤ 3*r.spacing j) :
      liftAt p (ctr p Q) (v-p.shift i) = v := by
    have k : ‖v-ctr p Q‖ ≤ 2*width p Q := by
      rw [sub_right_comm,sub_sub,← hi] at h
      exact (norm_sub_le_norm_sub_add_norm_sub _ (liftAt p (ctr p Q) z) _).trans
        (by linarith [vertex_width R hx q,spacing_pos hx])
    rw [sub_eq_add_neg,← p.shift_neg,lift_add_period]
    exact liftAt_eq ((gauge_bound _ _).trans_lt (by linarith [width_small hx (vertex_reg q),p.pos]))
  refine ⟨_,shifted_support mx.1 i,_,shifted_support t i,a,b,?_⟩
  have my := inner_local (meet_near R hx q m b) (lift_support (shifted_support t i) _)
  rw [atLift y b] at my
  rw [liftLabel,liftLabel,atLift y b,atLift x a]
  exact (slice.edges x mx y my).mp n

lemma move_test (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (u : meets p Q z) (v : meets p B z) (m : x ∈ support p X)
    (d : ‖x-z‖ ≤ 3*r.spacing j) :
    act (move r j p X Q B) (liftLabel r j p X Q x) = liftLabel r j p X B x :=
  transport_label R hx pr q b m (meet_near R hx q u d) (meet_near R hx b v d)

lemma move_compose (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X) (c : C ∈ vertices r j p X)
    (u : meets p Q z) (v : meets p B z) (w : meets p C z) :
    join (move r j p X B C) (move r j p X Q B) = move r j p X Q C := by
  obtain ⟨x,mx,y,my,a,d,one⟩ := vertex_star R hx pr q u
  have eq (t) (m : t ∈ support p X) (e : ‖t-z‖ ≤ 3*r.spacing j) :
      act (join (move r j p X B C) (move r j p X Q B)) (liftLabel r j p X Q t) =
        act (move r j p X Q C) (liftLabel r j p X Q t) := by
    rw [act_join,move_test R hx pr q b u v m e,move_test R hx pr b c v w m e,
      move_test R hx pr q c u w m e]
  exact move_unique one (eq x mx a) (eq y my d)

lemma move_reverse (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (u : meets p Q z) (v : meets p B z) :
    move r j p X Q B = back (move r j p X B Q) := by
  obtain ⟨x,mx,y,my,a,d,one⟩ := vertex_star R hx pr q u
  have eq (t) (m : t ∈ support p X) (e : ‖t-z‖ ≤ 3*r.spacing j) :
      act (move r j p X Q B) (liftLabel r j p X Q t) =
        act (back (move r j p X B Q)) (liftLabel r j p X Q t) := by
    rw [move_test R hx pr q b u v m e,← move_test R hx pr b q v u m e,back_act]
  exact move_unique one (eq x mx a) (eq y my d)

lemma move_self (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (u : meets p Q z) : move r j p X Q Q = 0 := by
  obtain ⟨x,mx,y,my,a,d,one⟩ := vertex_star R hx pr q u
  exact move_unique one ((move_test R hx pr q q u u mx a).trans (act_zero _).symm)
    ((move_test R hx pr q q u u my d).trans (act_zero _).symm)

lemma move_parent (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (u : meets p Q z) (v : meets p B z)
    (nr : Q ≠ Code.root (vertices r j p X) p Q)
    (par : B = parent (vertices r j p X) p Q) : move r j p X Q B = 0 := by
  subst B
  have b := (parent_step q nr).1.2.1
  obtain ⟨x,mx,y,my,a,d,one⟩ := vertex_star R hx pr q u
  have eq (t) (m : t ∈ support p X) (e : ‖t-z‖ ≤ 3*r.spacing j) :
      act (move r j p X Q (parent (vertices r j p X) p Q)) (liftLabel r j p X Q t) =
        act 0 (liftLabel r j p X Q t) := by
    rw [move_test R hx pr q b u v m e,act_zero]
    have t₁ := meet_near R hx q u e
    have t₂ := meet_near R hx b v e
    have h := lift_align hx q b t₁ t₂
    unfold liftLabel
    rw [h]
    exact ((pr.1 Q q nr).2 _ ⟨inner_local t₁ (lift_support m _),
      h ▸ inner_local t₂ (lift_support m _)⟩).symm
  exact move_unique one (eq x mx a) (eq y my d)

end Orient.Rec.Fibre
