import Order.ForwardDisc

/-! Positions at a further conditional mean are compared in the lift
of the sample. The closest fixed particle controls the common drift. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell} {x y : Plane}
  {B : Book} {γ : ℝ} {b : Record} {z : b.Space}

lemma shift_moved (p : Period) (b : Record) (z : b.Space) (x : Plane) (i : Lattice) :
    moved p b z (x+p.shift i) = moved p b z x + p.shift i := by
  have e : p.wrap (x+p.shift i) = p.wrap x := by
    obtain ⟨k,t⟩ := (p.wrap_spec x).2
    conv_lhs => rw [t,add_assoc,← p.shift_add,p.wrap_shift (p.wrap_spec x).1]
  have h := displacement_eq (b := b) (p := p) (z := z) (x+p.shift i)
  rw [e,← displacement_eq x,displacement,displacement] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (by abel)

lemma mean_near (R : Ready r j) (hx : r.admissible j p X) (q : Q ∈ vertices r j p X)
    (d : Discrete r j B γ p X b) (hk : b.K = fixed r j p X)
    (rel : b.rel p r.a.ε b.lift z) (m : x ∈ support p X)
    (a : ‖x-ctr p Q‖ ≤ 1.52*width p Q) : ‖moved p b z x-ctr p Q‖ ≤ 2*width p Q := by
  obtain ⟨w,mw,small⟩ := leaf_pin hx (vertex_reg q).1
  obtain ⟨k,g⟩ := p.sep_approx small
  have u : w ∈ support p X := mem_iUnion₂.mpr
    ⟨w,⟨Finset.mem_image.mp (fixed_subset mw),fixed_domain hx mw⟩,0,by simp⟩
  have v := shifted_support u k
  have e : moved p b z (w-p.shift k) = w-p.shift k := by
    have f := moved_fixed d R.valid hx (x := w) (hk.symm ▸ mw) z
    rw [sub_eq_add_neg,← p.shift_neg,shift_moved,f]
  have t := (moves d R.valid hx rel).2 _ m _ v
  rw [e,sub_sub_sub_cancel_right] at t
  have l : ‖x-(w-p.shift k)‖ ≤ 133*width p Q := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ctr p Q) _).trans ?_
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    linarith [width_pos p Q]
  have s := mul_le_mul R.int.2.1 l (norm_nonneg _) (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by linarith [width_pos p Q])

lemma good_near (hx : r.admissible j p X) (q : Q ∈ vertices r j p X)
    (d : Discrete r j B γ p X b) (hk : b.K = fixed r j p X)
    (rel : b.rel p r.a.ε b.lift z) (hv : r.a.Valid) (mar : StarMargin r.a)
    (m : y ∈ support p (b.placed p z)) (a : ‖y-ctr p Q‖ ≤ 2*width p Q) :
    Good (r.spacing j) r.a.analytic (support p (b.placed p z)) (p.wrap y) := by
  obtain ⟨t,mt,et⟩ := support_wrap m
  rw [← et]
  have u := mt
  rw [Record.placed] at u
  rcases Finset.mem_union.mp u with h|h
  · have pin : t.1 ∈ fixed r j p X := by
      rw [← hk,d.pins]
      obtain ⟨i,mi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ mi
    have f := outside hx (vertex_reg q) pin
    rw [et,← p.wrap_eq (centre_domain (vertex_reg q).1),p.sep_wrap] at f
    exact (not_le.mpr (by linarith [width_pos p Q] : 2*width p Q < 24*width p Q)
      (f.trans ((p.sep_le_norm _ _).trans a))).elim
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
  apply analytic_stars hx hk d.pins d.card hv.2.2.1 d.placed mar rel i _ mt
  rw [← (Prod.mk.inj e).1]
  have a : sepDist p (p.wrap (z i)) (z i) = 0 := by
    simpa only [p.wrap_eq (p.wrap_spec _).1,p.sep_self] using
      (p.sep_wrap (p.wrap (z i)) (z i)).symm
  rw [a]; exact mul_nonneg (by positivity) (spacing_pos hx).le

def current (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell)
    (b : Record) (z : b.Space) := moved p b z ∘ forward r j p Q X

lemma mean_star (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (d : Discrete r j B γ p X b) (hk : b.K = fixed r j p X)
    (rel : b.rel p r.a.ε b.lift z) (mar : StarMargin r.a) (ha : r.a.analytic ≤ 1/1000)
    (v : Lattice) (bound : ‖triPoint 1 v-drawn r j p X Q‖ ≤ 1.4*side (r.a.M j) Q) :
    let P := current r j p X Q b z
    let Y := b.placed p z
    P v ∈ support p Y ∧ ‖P v-ctr p Q‖ ≤ 2*width p Q ∧
      Good (r.spacing j) r.a.analytic (support p Y) (p.wrap (P v)) ∧
      ∃ e, Defect P (r.spacing j) v e ∧ e^2 = errorAt r j p Y (p.wrap (P v)) := by
  intro P Y
  obtain ⟨m,_,a,f,sp⟩ := forward_star R hx pr hs q bound
  obtain ⟨mt,rt⟩ := moves d R.valid hx rel
  have u : P v ∈ support p Y := mt m.1
  have w : ‖P v-ctr p Q‖ ≤ 2*width p Q := mean_near R hx q d hk rel m.1 a
  have t := R.frozen hx 0
  have freeze : Frozen (r.spacing j) (r.spacing j) (r.a.tol j) r.a.τ :=
    ⟨t.pos,t.tau,t.small,t.lo,t.hi,by rw [div_self t.pos.ne',sub_self,abs_zero]; linarith [t.tau]⟩
  refine ⟨u,w,good_near hx q d hk rel R.valid mar u w,defect_error t.pos ha ?_ u
    (fun i => mt (f i))⟩
  exact drift_spokes (T := moved p b z) freeze R.int.2.1 sp fun i => rt _ (f i) _ m.1

end Orient.Rec.Fibre
