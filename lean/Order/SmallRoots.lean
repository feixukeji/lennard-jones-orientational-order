import Order.Bridge
import Order.MixedVertex

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

private lemma root_side_le {V : Finset Cell} {B : Cell} (p : Period) (M : ℕ) (m : B ∈ V) :
    side M (Code.root V p B) ≤ side M B := by
  have mb : B ∈ component V p B := Finset.mem_filter.mpr ⟨m, .refl⟩
  have d : B.1 ≤ (Code.root V p B).1 := by
    rw [(Code.root_spec (p := p) m).2]
    exact Finset.le_sup (f := Prod.fst) mb
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity : 0 < (2:ℝ)^B.1)
    (pow_le_pow_right₀ (by norm_num) d)

private lemma leaf_owned {a : Params} {M : ℕ} {p : Period} {K : Finset Plane} {B : Cell}
    (hd : 0 < a.deepFactor) (b : B ∈ leaves a M p K) :
    ∃ z : Board (Nat.clog 2 M), owner (Nat.clog 2 M) (leaves a M p K) z = B := by
  let l := Nat.clog 2 M
  have u : (startAt l B).1 + span l B ≤ 2^l := projection_bound b false
  have v : (startAt l B).2 + span l B ≤ 2^l := projection_bound b true
  have s := span_pos l B
  refine ⟨((startAt l B).1, (startAt l B).2), owner_eq hd b (blockAt_iff.mpr ?_)⟩
  dsimp only
  rw [ZMod.val_natCast_of_lt (by omega : (startAt l B).1 < 2^l),
    ZMod.val_natCast_of_lt (by omega : (startAt l B).2 < 2^l)]
  exact ⟨le_rfl, Nat.lt_add_of_pos_right s, le_rfl, Nat.lt_add_of_pos_right s⟩

private lemma nonvertex_leaf {r : Run} {j : ℕ} {p : Period} {X : Cloud}
    (hd : 0 < r.a.deepFactor) (hx : r.admissible j p X) :
    ∃ B ∈ leaves r.a (r.a.M j) p (fixed r j p X), B ∉ vertices r j p X := by
  obtain ⟨x, mx⟩ := fixed_nonempty hx
  have dom := fixed_domain hx mx
  obtain ⟨i, hi⟩ := covering_leaf hd dom (r.a.M j) (fixed r j p X)
  let B := addr p x i
  refine ⟨B, hi, fun v => ?_⟩
  have far := outside hx (vertex_reg v) mx
  have close := (p.sep_le_norm x (ctr p B)).trans (norm_gauge p _)
  have d : gauge p (x - ctr p B) ≤ width p B/2 := inside_addr dom i
  linarith only [far, close, d, width_pos p B]

private lemma endpoint_meets {l : ℕ} {B : Cell} (p : Period) (e : Bonds (2^l))
    (le : B.1 ≤ l) (m : blockAt l B (endpoint e)) : meets p B (cornerAt p l e.1) := by
  apply block_corner p e.1 le
  rcases e with ⟨z, _|_⟩
  · exact .inr (.inl m)
  · exact .inr (.inr (.inl m))

theorem root_size {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}
    (R : Ready r j) (hx : r.admissible j p X) (m : Q ∈ vertices r j p X)
    (rootQ : Q = Code.root (vertices r j p X) p Q) :
    side (r.a.M j) Q ≤ 2*Code.threshold r.a := by
  by_contra large
  let M := r.a.M j
  let l := Nat.clog 2 M
  let K := fixed r j p X
  let S := leaves r.a M p K
  let V := vertices r j p X
  let A := owner l S
  let P := fun B => B ∈ V ∧ Code.root V p B = Q
  let g := fun z : Board l => if P (A z) then (1 : ZMod 2) else 0
  have hd : 0 < r.a.deepFactor := by linarith [R.int.1]
  -- A component with a large root cannot meet a leaf outside the vertex set.
  have stays {B C : Cell} {z : Plane} (b : P B) (c : C ∈ S)
      (u : meets p B z) (v : meets p C z) : C ∈ V := by
    by_contra n
    have le := root_side_le p M b.1
    rw [b.2] at le
    exact large (le.trans (mixed_size R hx b.1 c n u v))
  have along (e : Bonds (2^l)) : g (endpoint e) = g e.1 := by
    obtain ⟨b, mb⟩ := owner_spec hd M p K e.1
    obtain ⟨c, mc⟩ := owner_spec hd M p K (endpoint e)
    have u : meets p (A e.1) (cornerAt p l e.1) :=
      block_corner p e.1 (valid_cell b).1 (.inl mb)
    have v : meets p (A (endpoint e)) (cornerAt p l e.1) :=
      endpoint_meets p e (valid_cell c).1 mc
    have same (s : A e.1 ∈ V) (t : A (endpoint e) ∈ V) :
        Code.root V p (A e.1) = Code.root V p (A (endpoint e)) := by
      by_cases eq : A e.1 = A (endpoint e)
      · rw [eq]
      exact root_adjacent ⟨s, t, eq, .inl (bond_touching b c eq e mb mc)⟩
    have iff : P (A (endpoint e)) ↔ P (A e.1) := by
      constructor
      · intro t
        have s := stays t b v u
        exact ⟨s, (same s t.1).trans t.2⟩
      · intro s
        have t := stays s c u v
        exact ⟨t, (same s.1 t).symm.trans s.2⟩
    exact if_congr iff rfl rfl
  obtain ⟨z, hz⟩ := leaf_owned hd (vertex_reg m).1
  obtain ⟨B, b, n⟩ := nonvertex_leaf hd hx
  obtain ⟨w, hw⟩ := leaf_owned hd b
  have yes : P (A z) := by rw [show A z = Q from hz]; exact ⟨m, rootQ.symm⟩
  have no : ¬ P (A w) := by rw [show A w = B from hw]; exact fun h => n h.1
  have eq := grid_constant g along z w
  rw [show g z = 1 from ite_eq_left yes, show g w = 0 from ite_eq_right no] at eq
  exact one_ne_zero eq

end Orient.Rec.Fibre
