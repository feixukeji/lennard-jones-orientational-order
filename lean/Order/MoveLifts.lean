import Order.ChartOverlap

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B : Cell} {x y : Plane}

def liftLabel (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) (x : Plane) :=
  Code.atlas r j p Q X (liftAt p (ctr p Q) x)

def move (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q B : Cell) : Move :=
  if h : Q ∈ vertices r j p X ∧ B ∈ vertices r j p X ∧
      ∃ t, transition r j p X Q B t then h.2.2.choose else 0

lemma move_spec (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X) :
    transition r j p X Q B (move r j p X Q B) := by
  have h := transition_exists R hx pr q b
  rw [move,dite_eq_left ⟨q,b,h⟩]
  exact h.choose_spec

lemma gauge_rev (p : Period) (x y : Plane) : gauge p (x-y) = gauge p (y-x) := by
  rw [← neg_sub y x]
  simp only [Code.gauge,map_neg,PiLp.neg_apply,mul_neg,neg_div,neg_sub_neg,abs_neg]
  rw [abs_sub_comm]

lemma gauge_tri (p : Period) (x y z : Plane) :
    gauge p (x-z) ≤ gauge p (x-y) + gauge p (y-z) := by
  simpa using gauge_add p (x-y) (y-z)

lemma lift_add_period (p : Period) (c x : Plane) (w : Lattice) :
    liftAt p c (x+p.shift w) = liftAt p c x := by
  obtain ⟨k,hk⟩ := (p.wrap_spec x).2
  have e : p.wrap (x+p.shift w) = p.wrap x := by
    conv_lhs => rw [hk,add_assoc,← p.shift_add,p.wrap_shift (p.wrap_spec x).1]
  rw [← lift_wrap p c (x+p.shift w),e,lift_wrap]

lemma lift_support (m : x ∈ support p X) (c : Plane) : liftAt p c x ∈ support p X :=
  shifted_support m _

lemma lift_align (hx : r.admissible j p X) (q : Q ∈ vertices r j p X)
    (b : B ∈ vertices r j p X) (u : inner p Q (liftAt p (ctr p Q) x))
    (v : inner p B (liftAt p (ctr p B) x)) :
    liftAt p (ctr p B) x = liftAt p (ctr p Q) x + offset p Q B := by
  let y := liftAt p (ctr p Q) x
  let z := liftAt p (ctr p B) x
  have step : ∃ k, z-y = p.shift k := by
    obtain ⟨i,a⟩ : ∃ i, y = x - p.shift i := ⟨_,rfl⟩
    obtain ⟨k,c⟩ : ∃ k, z = x - p.shift k := ⟨_,rfl⟩
    exact ⟨i-k,by rw [a,c,p.shift_sub]; abel⟩
  have d : gauge p (ctr p Q+(z-y)-ctr p B) < p.L/2 := by
    rw [show ctr p Q+(z-y)-ctr p B = (ctr p Q-y)+(z-ctr p B) by abel]
    apply (gauge_add _ _ _).trans_lt
    rw [gauge_rev]
    exact (add_le_add u v).trans_lt (by
      linarith [width_small hx (vertex_reg q),width_small hx (vertex_reg b),p.pos])
  have eq := liftAt_eq d
  obtain ⟨k,hk⟩ := step
  conv_lhs at eq => rw [hk,lift_add_period]
  change z = y + (liftAt p (ctr p B) (ctr p Q) - ctr p Q)
  rw [eq]; abel

lemma transport_label (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (m : x ∈ support p X) (u : inner p Q (liftAt p (ctr p Q) x))
    (v : inner p B (liftAt p (ctr p B) x)) :
    act (move r j p X Q B) (liftLabel r j p X Q x) = liftLabel r j p X B x := by
  have e := lift_align hx q b u v
  unfold liftLabel
  rw [e]
  exact (move_spec R hx pr q b _ ⟨lift_support m _,u,e ▸ v⟩).symm

lemma innermost (hx : r.admissible j p X) (q : Q ∈ vertices r j p X)
    (u : inner p Q x) : liftAt p (ctr p Q) x = x :=
  liftAt_eq (u.trans_lt (by linarith [width_small hx (vertex_reg q),p.pos]))

lemma same_tag (pr : Predictions r j p X)
    (q : Q ∈ vertices r j p X) (mx : x ∈ support p X) (my : y ∈ support p X)
    (u : inner p Q (liftAt p (ctr p Q) x)) (v : inner p Q (liftAt p (ctr p Q) y))
    (h : liftLabel r j p X Q x = liftLabel r j p X Q y) :
    p.wrap x = p.wrap y := by
  have a := inner_local u (lift_support mx _)
  have b := inner_local v (lift_support my _)
  have e := (prediction_ok pr (vertex_reg q) ⟨_,a⟩).1 a b h
  have w (x : Plane) : p.wrap (liftAt p (ctr p Q) x) = p.wrap x := by
    obtain ⟨i,hi⟩ : ∃ i, liftAt p (ctr p Q) x = x-p.shift i := ⟨_,rfl⟩
    obtain ⟨l,hl⟩ := (p.wrap_spec x).2
    rw [hi,show x-p.shift i = p.wrap x + p.shift (l-i) by rw [p.shift_sub,← add_sub_assoc,← hl],
      p.wrap_shift (p.wrap_spec x).1]
  exact (w x).symm.trans ((congrArg p.wrap e).trans (w y))

end Orient.Rec.Fibre
