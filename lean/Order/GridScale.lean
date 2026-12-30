import Order.GridInterval
import Order.VertexStar

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def cornerPos {l : ℕ} (z : Board l) (t : Bool × Bool) :=
  if t.2 then North (if t.1 then East z else z) else if t.1 then East z else z

variable {a : Params} {M : ℕ} {p : Period} {K : Finset Plane} {Q B : Cell}

lemma projection_bound (m : Q ∈ leaves a M p K) (b : Bool) :
    projection (Nat.clog 2 M) Q b + span (Nat.clog 2 M) Q ≤ 2^Nat.clog 2 M := by
  obtain ⟨h,x,y⟩ := valid_cell m
  cases b
  · exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt x)).trans_eq
      (span_eq h) |>.trans' (by rw [Nat.succ_mul]; exact le_rfl)
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt y)).trans_eq
    (span_eq h) |>.trans' (by rw [Nat.succ_mul]; exact le_rfl)

def axisAt (p : Period) (b : Bool) := if b then p.v else p.u

lemma gap_scale {l : ℕ} (p : Period) (a : Bool) (i : Lattice) (hq : Q.1 ≤ l) (hb : B.1 ≤ l) :
    let k := if a then i.2 else i.1
    axisAt p a (ctr p B + p.shift i - ctr p Q) =
      (endpointGap l Q B a k:ℝ) * (p.L/2^l/2) := by
  have aux (A : Cell) (h : A.1 ≤ l) :
      axisAt p a (ctr p A) = (2*(projection l A a:ℝ) + (span l A:ℝ)) * (p.L/2^l/2) := by
    have scale : (2:ℝ)^l = 2^A.1 * (span l A:ℝ) := by exact_mod_cast (span_eq h).symm
    have hs : (0:ℝ) < span l A := by exact_mod_cast span_pos l A
    cases a <;> simp only [projection,axisAt,Bool.false_eq_true,↓reduceIte,startAt,
      (ctr_coords p A).1,(ctr_coords p A).2,Nat.cast_mul,scale] <;> field_simp
  intro k
  have e : axisAt p a (ctr p B + p.shift i - ctr p Q) =
      axisAt p a (ctr p B) + (k:ℝ)*p.L - axisAt p a (ctr p Q) := by
    cases a <;> simp only [axisAt,k,Bool.false_eq_true,↓reduceIte,
      (p.uv_sub _ _).1,(p.uv_sub _ _).2,(p.uv_shift _ _).1,(p.uv_shift _ _).2]
  rw [e,aux B hb,aux Q hq,endpointGap]
  push_cast
  field_simp
  ring

lemma span_width {l : ℕ} (p : Period) (h : Q.1 ≤ l) :
    (span l Q : ℝ) * (p.L/2^l) = width p Q := by
  have scale : (2:ℝ)^l = 2^Q.1 * (span l Q:ℝ) := by exact_mod_cast (span_eq h).symm
  have hs : (0:ℝ) < span l Q := by exact_mod_cast span_pos l Q
  rw [scale,width]; field_simp

lemma contact_positions (q : Q ∈ leaves a M p K) (b : B ∈ leaves a M p K)
    (h : gauge p (liftAt p (ctr p Q) (ctr p B) - ctr p Q) ≤ (width p Q+width p B)/2) :
    ∃ z : Board (Nat.clog 2 M), ∃ u v : Bool × Bool,
      blockAt (Nat.clog 2 M) Q (cornerPos z u) ∧ blockAt (Nat.clog 2 M) B (cornerPos z v) ∧
      (touching p Q B → u.1 = v.1 ∨ u.2 = v.2) := by
  let l := Nat.clog 2 M
  obtain ⟨i,hi⟩ := lift_period p (ctr p Q) (ctr p B)
  let z := liftAt p (ctr p Q) (ctr p B) - ctr p Q
  let s := (span l Q:ℤ) + span l B
  let k := p.L/2^l/2
  have kpos : 0 < k := half_pos (div_pos p.pos (by positivity))
  have sc : (s:ℝ)*k = (width p Q+width p B)/2 := by
    unfold s k
    push_cast
    rw [← span_width (l := l) p (valid_cell q).1,← span_width (l := l) p (valid_cell b).1]
    ring
  have e (t : Bool) : |(endpointGap l Q B t (if t then i.2 else i.1):ℝ)| * k =
      |axisAt p t z| := by
    unfold z
    rw [hi,gap_scale (l := l) p t i (valid_cell q).1 (valid_cell b).1,abs_mul,abs_of_pos kpos]
  have bound (t : Bool) : |endpointGap l Q B t (if t then i.2 else i.1)| ≤ s := by
    have m : |axisAt p t z| ≤ (width p Q+width p B)/2 := by
      cases t
      · exact (max_le_iff.mp h).1
      exact (max_le_iff.mp h).2
    have a := le_of_mul_le_mul_right (((e t).trans_le m).trans_eq sc.symm) kpos
    exact_mod_cast a
  have strict (t : Bool) (m : |axisAt p t z| < (width p Q+width p B)/2) :
      |endpointGap l Q B t (if t then i.2 else i.1)| < s := by
    have a := lt_of_mul_lt_mul_right (((e t).trans_lt m).trans_eq sc.symm) kpos.le
    exact_mod_cast a
  obtain ⟨w,u,v,mu,mv,ex,ey⟩ := integer_contact (Q := Q) (B := B) (i := i)
    (l := l) (bound false) (bound true) (projection_bound q) (projection_bound b)
  refine ⟨w,u,v,mu,mv,?_⟩
  rintro (m|m)
  · exact .inr (ey (strict true m.2))
  exact .inl (ex (strict false m.2))

end Orient.Rec.Fibre
