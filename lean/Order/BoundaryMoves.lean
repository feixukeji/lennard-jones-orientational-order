import Order.MatchedCopies
import Order.MixedVertex

/-! At a vertex incident to an inactive cell the grid precision already
resolves the relative translation. No additional integer is recorded. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q B T : Cell}
  {i k : Lattice} {x y x' y' z : Plane}

lemma corner_candidate (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X) (u : meets p Q z)
    (m : x ∈ support p X) (d : ‖x-z‖ ≤ 3*r.spacing j) :
    (liftLabel r j p X Q x,liftAt p (ctr p Q) x) ∈ candidates r j p X Q := by
  obtain ⟨v,e⟩ := lift_period p (ctr p Q) z
  apply inside_candidate hx pr (vertex_reg q) hs (lift_support m _)
  have t := gauge_tri p (x+p.shift v) (z+p.shift v) (ctr p Q)
  rw [add_sub_add_right_eq_sub,← e] at t
  exact (nearest p x (ctr p Q) v).trans (t.trans ((add_le_add (gauge_bound _ _) u).trans
    (by linarith [vertex_width R hx q,spacing_pos hx])))

lemma lift_same_period (p : Period) (z x : Plane) : p.wrap (liftAt p z x) = p.wrap x := by
  obtain ⟨i,e⟩ := lift_period p z x
  obtain ⟨k,t⟩ := (p.wrap_spec x).2
  rw [e]
  conv_lhs => rw [t,add_assoc,← p.shift_add,p.wrap_shift (p.wrap_spec x).1]

lemma move_off (ne : Q ∉ vertices r j p X ∨ B ∉ vertices r j p X) :
    move r j p X Q B = 0 := by
  unfold move
  split
  next h => exact (ne.elim (fun n => n h.1) (fun n => n h.2.1)).elim
  rfl

lemma Paired.boundary (h : Paired r j p X Y) (R : Ready r j)
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000)
    (u : meets p Q z) (v : meets p B z) (w : meets p T z)
    (l : T ∈ leaves r.a (r.a.M j) p (fixed r j p X)) (ne : T ∉ vertices r j p X) :
    move r j p X Q B = move r j p Y Q B := by
  by_cases c : Q ∈ vertices r j p X ∧ B ∈ vertices r j p X
  swap
  · have off : Q ∉ vertices r j p X ∨ B ∉ vertices r j p X := not_and_or.mp c
    rw [move_off off,move_off (h.vertices_eq ▸ off)]
  obtain ⟨q,b⟩ := c
  have sq := mixed_size R h.1 q l ne u w
  have sb := mixed_size R h.1 b l ne v w
  have agree (t) (m : t ∈ support p X) (d : ‖t-z‖ ≤ 3*r.spacing j) :
      act (move r j p X Q B) (liftLabel r j p X Q t) =
        act (move r j p Y Q B) (liftLabel r j p X Q t) := by
    have a := corner_candidate R h.1 h.2.2.1 hs q u m d
    have c := corner_candidate R h.1 h.2.2.1 hs b v m d
    obtain ⟨y,a'⟩ := h.copy R hs (vertex_reg q).1 a
    obtain ⟨y',c'⟩ := h.copy R hs (vertex_reg b).1 c
    have t := h.short_match R hp (vertex_reg q).1 (vertex_reg b).1 sq sb a c a' c'
      (by rw [lift_same_period,lift_same_period])
    exact (move_test R h.1 h.2.2.1 q b u v m d).trans (wrap_transport R h.2.1 h.2.2.2.1 hs
      (h.vertices_eq ▸ q) (h.vertices_eq ▸ b) a' c' t).symm
  obtain ⟨x,m,y,n,a,d,one⟩ := vertex_star R h.1 h.2.2.1 q u
  exact move_unique one (agree x m a) (agree y n d)

lemma Paired.regular_match (h : Paired r j p X Y) (R : Ready r j)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (a : (i,x) ∈ candidates r j p X Q) (c : (k,y) ∈ candidates r j p X B)
    (a' : (i,x') ∈ candidates r j p Y Q) (c' : (k,y') ∈ candidates r j p Y B)
    (eq : p.wrap x = p.wrap y) (motions : move r j p X Q B = move r j p Y Q B) :
    p.wrap x' = p.wrap y' := by
  have qb := (Finset.mem_filter.mp (near_centres h.1 h.2.2.1 hs q b a c eq)).2
  rw [p.sep_symm,add_comm (width p Q)] at qb
  have wide : width p Q ≤ 2*width p B := by
    have t := mul_le_mul_of_nonneg_right
      (comparable_sides h.1 (vertex_reg q) (vertex_reg b).1 qb) (spacing_pos h.1).le
    rw [mul_assoc,side_eq h.1.1,side_eq h.1.1] at t
    exact t
  have dx : ‖x'-x‖ ≤ 0.04*width p B := by
    rw [norm_sub_rev]
    exact (h.distance q a a').trans (by
      linarith [mul_le_mul_of_nonneg_right hs (width_pos p Q).le])
  have lift : liftAt p (ctr p B) x = y := by
    have inn : inner p B y := (candidate_gauge h.1 h.2.2.1 hs b c).trans
      (by linarith [width_pos p B])
    rw [← lift_wrap,eq,lift_wrap,innermost h.1 b inn]
  have near : inner p B (liftAt p (ctr p B) x') := by
    obtain ⟨v,e⟩ := lift_period p (ctr p B) x
    have t := gauge_tri p (x'+p.shift v) (x+p.shift v) (ctr p B)
    rw [add_sub_add_right_eq_sub,← e,lift] at t
    exact (nearest p x' (ctr p B) v).trans (t.trans
      ((add_le_add (gauge_bound _ _) (candidate_gauge h.1 h.2.2.1 hs b c)).trans
        (by linarith [width_pos p B])))
  have q' := h.vertices_eq ▸ q
  have b' := h.vertices_eq ▸ b
  obtain ⟨u,t,m⟩ := candidate_tag h.2.1 h.2.2.2.1 hs q' a'
  obtain ⟨v,s,n⟩ := candidate_tag h.2.1 h.2.2.2.1 hs b' c'
  apply same_tag h.2.2.2.1 b' m n near v
  rw [← transport_label R h.2.1 h.2.2.2.1 q' b' m u near,t,s,← motions]
  exact wrap_transport R h.1 h.2.2.1 hs q b a c eq

end Orient.Rec.Fibre
