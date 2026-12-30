import Order.GridScale
import Order.GridPaths

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def locked (p : Period) (V : Finset Cell) (Q B : Cell) :=
  Q = B ∨ Q ∉ V ∨ B ∉ V ∨
    (Q ≠ Code.root V p Q ∧ B = parent V p Q) ∨
    (B ≠ Code.root V p B ∧ Q = parent V p B)

def frozenGrid (l : ℕ) (p : Period) (S V : Finset Cell) :=
  Finset.univ.filter fun e : Bonds (2^l) =>
    locked p V (owner l S e.1) (owner l S (endpoint e))

variable {a : Params} {p : Period} {M : ℕ} {K : Finset Plane} {V : Finset Cell}

-- Rounding the two period coordinates minimizes each error separately.
private lemma nearest_axis (p : Period) (x z : Plane) (k : Lattice) (b : Bool) :
    |axisAt p b (liftAt p z x - z)| ≤ |axisAt p b (x + p.shift k - z)| := by
  have near (t : ℝ) (m : ℤ) : |t - ⌊t/p.L+1/2⌋*p.L| ≤ |t + m*p.L| := by
    have h := mul_le_mul_of_nonneg_right (round_le (t/p.L) (-m)) (abs_nonneg p.L)
    rwa [← abs_mul, ← abs_mul, sub_mul, sub_mul, div_mul_cancel₀ _ p.pos.ne',
      round_eq, Int.cast_neg, neg_mul, sub_neg_eq_add] at h
  let i : Lattice := (⌊p.u (x-z)/p.L+1/2⌋, ⌊p.v (x-z)/p.L+1/2⌋)
  change |axisAt p b (x - p.shift i - z)| ≤ _
  rw [show x - p.shift i - z = (x-z) + p.shift (-i) by rw [p.shift_neg]; abel,
    add_sub_right_comm]
  cases b <;> simp only [axisAt, Bool.false_eq_true, ↓reduceIte,
    (p.uv_shift _ _).1, (p.uv_shift _ _).2, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    neg_mul, ← sub_eq_add_neg] <;> exact near _ _

-- A unit step on the torus can be lifted to an actual unit step in ℤ.
private lemma step_index {l : ℕ} (x : ZMod (2^l)) :
    ∃ i : ℤ, ((x+1).val : ℤ) + i * (2:ℤ)^l = x.val + 1 := by
  have v : (x+1).val = (x.val+1) % 2^l := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  refine ⟨((x.val+1)/2^l : ℕ), ?_⟩
  rw [v, mul_comm]
  exact_mod_cast Nat.mod_add_div (x.val+1) (2^l)

private lemma bond_gaps {l : ℕ} {Q B : Cell} (e : Bonds (2^l))
    (mq : blockAt l Q e.1) (mb : blockAt l B (endpoint e)) :
    let s := (span l Q : ℤ) + span l B
    ∃ i : Lattice, |endpointGap l Q B false i.1| ≤ s ∧ |endpointGap l Q B true i.2| ≤ s ∧
      (|endpointGap l Q B false i.1| < s ∨ |endpointGap l Q B true i.2| < s) := by
  rw [blockAt_iff] at mq mb
  rcases e with ⟨z, _|_⟩ <;>
    simp only [endpoint, East, North, Bool.false_eq_true, ↓reduceIte] at mq mb
  · obtain ⟨i, hi⟩ := step_index z.1
    refine ⟨(i,0), ?_, ?_, .inr ?_⟩ <;>
      simp only [endpointGap, projection, Bool.false_eq_true, ↓reduceIte, zero_mul,
        abs_le, abs_lt] <;> omega
  · obtain ⟨i, hi⟩ := step_index z.2
    refine ⟨(0,i), ?_, ?_, .inl ?_⟩ <;>
      simp only [endpointGap, projection, Bool.false_eq_true, ↓reduceIte, zero_mul,
        abs_le, abs_lt] <;> omega

lemma bond_touching {Q B : Cell} (q : Q ∈ leaves a M p K) (b : B ∈ leaves a M p K)
    (ne : Q ≠ B) (e : Bonds (2^Nat.clog 2 M))
    (mq : blockAt (Nat.clog 2 M) Q e.1) (mb : blockAt (Nat.clog 2 M) B (endpoint e)) :
    touching p Q B := by
  let l := Nat.clog 2 M
  let s := (span l Q : ℤ) + span l B
  let k := p.L/2^l/2
  have hk : 0 < k := half_pos (div_pos p.pos (by positivity))
  have sc : (s:ℝ)*k = (width p Q + width p B)/2 := by
    unfold s k
    push_cast
    rw [← span_width (l := l) p (valid_cell q).1, ← span_width (l := l) p (valid_cell b).1]
    ring
  have gap (t : Bool) (r : Lattice) :
      |axisAt p t (ctr p B + p.shift r - ctr p Q)| =
        (|endpointGap l Q B t (if t then r.2 else r.1)| : ℤ) * k := by
    rw [gap_scale (l := l) p t r (valid_cell q).1 (valid_cell b).1, abs_mul,
      abs_of_pos hk, Int.cast_abs]
  obtain ⟨i, hi⟩ := lift_period p (ctr p Q) (ctr p B)
  obtain ⟨j, jx, jy, strict⟩ := bond_gaps e mq mb
  have best (t : Bool) :
      |endpointGap l Q B t (if t then i.2 else i.1)| ≤
      |endpointGap l Q B t (if t then j.2 else j.1)| := by
    have h := nearest_axis p (ctr p B) (ctr p Q) j t
    rw [hi, gap, gap] at h
    exact Int.cast_le.mp (le_of_mul_le_mul_right h hk)
  let dx := |endpointGap l Q B false i.1|
  let dy := |endpointGap l Q B true i.2|
  have hx : dx ≤ s := (best false).trans jx
  have hy : dy ≤ s := (best true).trans jy
  have one : dx < s ∨ dy < s :=
    strict.imp (fun h => (best false).trans_lt h) (fun h => (best true).trans_lt h)
  -- Strict overlap on both axes would put a fine cell in both leaves.
  have disj (u : dx < s) (v : dy < s) : False := by
    obtain ⟨z,r,t,mr,mt,ex,ey⟩ := integer_contact (l := l) (Q := Q) (B := B) (i := i)
      hx hy (projection_bound q) (projection_bound b)
    have eq : r = t := Prod.ext (ex u) (ey v)
    subst t
    exact ne (block_unique q b (valid_cell q).1 (valid_cell b).1 mr mt)
  let d := liftAt p (ctr p Q) (ctr p B) - ctr p Q
  let w := (width p Q + width p B)/2
  change (|axisAt p false d| = w ∧ |axisAt p true d| < w) ∨
    (|axisAt p true d| = w ∧ |axisAt p false d| < w)
  unfold d w
  rw [hi, gap, gap, ← sc]
  change ((dx:ℝ)*k = s*k ∧ (dy:ℝ)*k < s*k) ∨ ((dy:ℝ)*k = s*k ∧ (dx:ℝ)*k < s*k)
  rcases one with u | v
  · have eq := hy.eq_or_lt.resolve_right (disj u)
    exact .inr ⟨by rw [eq], mul_lt_mul_of_pos_right (Int.cast_lt.mpr u) hk⟩
  · have eq := hx.eq_or_lt.resolve_right (fun u => disj u v)
    exact .inl ⟨by rw [eq], mul_lt_mul_of_pos_right (Int.cast_lt.mpr v) hk⟩

private lemma corner_bond {l : ℕ} (z : Board l) (u v : Bool × Bool)
    (same : u.1 = v.1 ∨ u.2 = v.2) :
    cornerPos z u = cornerPos z v ∨
    (∃ t, endpoint (cornerPos z u,t) = cornerPos z v) ∨
    (∃ t, endpoint (cornerPos z v,t) = cornerPos z u) := by
  rcases u with ⟨_|_, _|_⟩ <;> rcases v with ⟨_|_, _|_⟩ <;>
    simp [cornerPos, Bool.exists_bool, endpoint, East, North] at same ⊢

private lemma root_value (F : Cell → ZMod 2)
    (step : ∀ Q ∈ V, Q ≠ Code.root V p Q → F Q = F (parent V p Q)) :
    ∀ Q ∈ V, F Q = F (Code.root V p Q) := by
  suffices ∀ n, ∀ Q ∈ V, depth V p Q = n → F Q = F (Code.root V p Q) from
    fun Q hQ => this _ Q hQ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hQ d
    by_cases r : Q = Code.root V p Q
    · exact congrArg F r
    obtain ⟨e, hd⟩ := parent_step hQ r
    rw [step Q hQ r, root_adjacent e]
    exact ih _ (by omega : depth V p (parent V p Q) < n) _ e.2.1 rfl

theorem tree_spans (hd : 0 < a.deepFactor) (sub : V ⊆ leaves a M p K) :
    Determines (frozenGrid (Nat.clog 2 M) p (leaves a M p K) V) := by
  intro g h
  let l := Nat.clog 2 M
  let S := leaves a M p K
  let A := owner l S
  have fixed (e : Bonds (2^l)) (t : locked p V (A e.1) (A (endpoint e))) :
      g (endpoint e) = g e.1 := h e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t⟩)
  let F (Q : Cell) := g ((startAt l Q).1, (startAt l Q).2)
  have value {Q} (q : Q ∈ S) {z : Board l} (m : blockAt l Q z) : g z = F Q := by
    apply block_constant (l := l) (Q := Q) g _ m
    · have u : (startAt l Q).1 + span l Q ≤ 2^l := projection_bound q false
      have v : (startAt l Q).2 + span l Q ≤ 2^l := projection_bound q true
      have s := span_pos l Q
      rw [blockAt_iff]
      dsimp only
      rw [ZMod.val_natCast_of_lt (by omega : (startAt l Q).1 < 2^l),
        ZMod.val_natCast_of_lt (by omega : (startAt l Q).2 < 2^l)]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right s, le_rfl, Nat.lt_add_of_pos_right s⟩
    · intro e u v
      exact fixed e (.inl ((owner_eq hd q u).trans (owner_eq hd q v).symm))
  have cross {Q B} (q : Q ∈ V) (b : B ∈ V) (t : touching p Q B)
      (fwd : locked p V Q B) (rev : locked p V B Q) : F Q = F B := by
    have close : gauge p (liftAt p (ctr p Q) (ctr p B) - ctr p Q) ≤
        (width p Q + width p B)/2 := by
      rcases t with ⟨u,v⟩ | ⟨v,u⟩ <;> exact max_le u.le v.le
    obtain ⟨z,u,v,mu,mv,adj⟩ := contact_positions (sub q) (sub b) close
    have ou : A (cornerPos z u) = Q := owner_eq hd (sub q) mu
    have ov : A (cornerPos z v) = B := owner_eq hd (sub b) mv
    rw [← value (sub q) mu, ← value (sub b) mv]
    rcases corner_bond z u v (adj t) with eq | ⟨i, e⟩ | ⟨i, e⟩
    · rw [eq]
    · rw [← e]
      exact (fixed (cornerPos z u,i) (by rw [e, ov]; exact ou.symm ▸ fwd)).symm
    · rw [← e]
      exact fixed (cornerPos z v,i) (by rw [e, ou]; exact ov.symm ▸ rev)
  have roots : ∀ Q ∈ V, F Q = F (Code.root V p Q) := by
    apply root_value
    intro Q q nr
    have edge := (parent_step q nr).1
    have fwd : locked p V Q (parent V p Q) := .inr (.inr (.inr (.inl ⟨nr,rfl⟩)))
    have rev : locked p V (parent V p Q) Q := .inr (.inr (.inr (.inr ⟨nr,rfl⟩)))
    rcases edge.2.2.2 with t | t
    · exact cross q edge.2.1 t fwd rev
    · exact (cross edge.2.1 q t rev fwd).symm
  intro e
  by_cases t : locked p V (A e.1) (A (endpoint e))
  · exact fixed e t
  obtain ⟨q,mq⟩ := owner_spec hd M p K e.1
  obtain ⟨b,mb⟩ := owner_spec hd M p K (endpoint e)
  have u : A e.1 ∈ V := by by_contra n; exact t (.inr (.inl n))
  have v : A (endpoint e) ∈ V := by by_contra n; exact t (.inr (.inr (.inl n)))
  have ne : A e.1 ≠ A (endpoint e) := fun eq => t (.inl eq)
  have adj : edge V p (A e.1) (A (endpoint e)) :=
    ⟨u, v, ne, .inl (bond_touching q b ne e mq mb)⟩
  calc
    g (endpoint e) = F (A (endpoint e)) := value b mb
    _ = F (Code.root V p (A (endpoint e))) := roots _ v
    _ = F (Code.root V p (A e.1)) := congrArg F (root_adjacent adj).symm
    _ = F (A e.1) := (roots _ u).symm
    _ = g e.1 := (value q mq).symm

end Orient.Rec.Fibre
