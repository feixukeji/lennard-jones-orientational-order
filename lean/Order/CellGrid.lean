import Order.DualTorus
import Order.LeafScales

/-! The uniform grid used only in the dual graph proof. Coordinates are
in units of its finest intervals. Each cell at a coarser level represents
an entire rectangle of grid points. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

abbrev Board (l : ℕ) := Grid (2^l)
def span (l : ℕ) (Q : Cell) : ℕ := 2^(l-Q.1)
def startAt (l : ℕ) (Q : Cell) : ℕ × ℕ :=
  (Q.2.1 * span l Q, Q.2.2 * span l Q)
def blockAt (l : ℕ) (Q : Cell) (z : Board l) :=
  z.1.val / span l Q = Q.2.1 ∧ z.2.val / span l Q = Q.2.2
def sampleCell (l : ℕ) (z : Board l) : Cell := (l,z.1.val,z.2.val)
def ancestor (l : ℕ) (z : Board l) (i : ℕ) : Cell :=
  (i,z.1.val/2^(l-i),z.2.val/2^(l-i))
def owner (l : ℕ) (S : Finset Cell) (z : Board l) :=
  if h : ∃ Q ∈ S, blockAt l Q z then h.choose else (0,0,0)

variable {l M : ℕ} {a : Params} {p : Period} {K : Finset Plane} {Q B : Cell}
  {z : Board l}

lemma span_pos (l : ℕ) (Q : Cell) : 0 < span l Q := by unfold span; positivity

lemma span_eq (h : Q.1 ≤ l) : 2^Q.1 * span l Q = 2^l := by
  rw [span,← pow_add,Nat.add_sub_of_le h]

lemma blockAt_iff : blockAt l Q z ↔
    (startAt l Q).1 ≤ z.1.val ∧ z.1.val < (startAt l Q).1 + span l Q ∧
    (startAt l Q).2 ≤ z.2.val ∧ z.2.val < (startAt l Q).2 + span l Q := by
  have e (i x : ℕ) : x/span l Q = i ↔ i*span l Q ≤ x ∧ x < i*span l Q + span l Q := by
    rw [← Nat.le_div_iff_mul_le (span_pos l Q),← Nat.succ_mul,
      ← Nat.div_lt_iff_lt_mul (span_pos l Q)]
    omega
  simp only [blockAt,e,startAt,and_assoc]

lemma block_ancestor (m : blockAt l Q z) : ancestor l z Q.1 = Q :=
  Prod.ext rfl (Prod.ext m.1 m.2)

lemma ancestor_test (i : ℕ) (z : Board l) : blockAt l (ancestor l z i) z := ⟨rfl,rfl⟩

lemma ancestor_lower (i j : ℕ) (z : Board l) (h : i ≤ j) (k : j ≤ l) :
    let T := ancestor l z j
    (i,T.2.1 / 2^(j-i), T.2.2 / 2^(j-i)) = ancestor l z i := by
  simp only [ancestor,Nat.div_div_eq_div_mul,← pow_add,show l-j+(j-i) = l-i by omega]

theorem block_unique (q : Q ∈ leaves a M p K) (b : B ∈ leaves a M p K)
    (lq : Q.1 ≤ l) (lb : B.1 ≤ l) (u : blockAt l Q z) (v : blockAt l B z) : Q = B := by
  have order {Q B : Cell} (q : Q ∈ leaves a M p K) (b : B ∈ leaves a M p K)
      (lb : B.1 ≤ l) (u : blockAt l Q z) (v : blockAt l B z) : B.1 ≤ Q.1 := by
    by_contra! lt
    have t := ancestor_lower _ _ z lt.le lb
    dsimp only at t
    rw [block_ancestor v,block_ancestor u] at t
    exact (Finset.mem_filter.mp b).2.2 _ lt (t.symm ▸ (Finset.mem_filter.mp q).2.1)
  have e := le_antisymm (order b q lq v u) (order q b lb u v)
  exact (block_ancestor u).symm.trans ((congrArg (ancestor l z) e).trans (block_ancestor v))

lemma block_exists (hd : 0 < a.deepFactor) (M : ℕ) (p : Period) (K : Finset Plane)
    (z : Board (Nat.clog 2 M)) :
    ∃ Q ∈ leaves a M p K, blockAt (Nat.clog 2 M) Q z := by
  let l := Nat.clog 2 M
  have last : stop a M p K (ancestor l z l) := by
    left
    change (M:ℝ)/2^l < 10000*(1+a.deepFactor)
    have h : (M:ℝ) ≤ 2^l := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) M
    exact ((div_le_one (by positivity)).mpr h).trans_lt (by linarith)
  have ex : ∃ i, stop a M p K (ancestor l z i) := ⟨_,last⟩
  let i := Nat.find ex
  have le : i ≤ l := Nat.find_min' ex last
  have bound (t : ZMod (2^l)) : t.val / 2^(l-i) < 2^i := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le le]
    exact ZMod.val_lt t
  refine ⟨ancestor l z i,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,
    Finset.mem_range.mpr (Nat.lt_succ_of_le le),Finset.mem_image.mpr
      ⟨_,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (bound z.1),Finset.mem_range.mpr
        (bound z.2)⟩,rfl⟩⟩,Nat.find_spec ex,?_⟩,ancestor_test _ _⟩
  intro k hk
  have t := ancestor_lower k i z (Nat.le_of_lt hk) le
  change ¬stop a M p K (k,(ancestor l z i).2.1/2^(i-k),(ancestor l z i).2.2/2^(i-k))
  rw [t]; exact Nat.find_min ex hk

lemma owner_spec (hd : 0 < a.deepFactor) (M : ℕ) (p : Period) (K : Finset Plane)
    (z : Board (Nat.clog 2 M)) :
    let Q := owner (Nat.clog 2 M) (leaves a M p K) z
    Q ∈ leaves a M p K ∧ blockAt (Nat.clog 2 M) Q z := by
  have e := block_exists hd M p K z
  dsimp only [owner]
  rw [dite_eq_left e]
  exact e.choose_spec

lemma owner_eq (hd : 0 < a.deepFactor) (q : Q ∈ leaves a M p K)
    {z : Board (Nat.clog 2 M)} (m : blockAt (Nat.clog 2 M) Q z) :
    owner (Nat.clog 2 M) (leaves a M p K) z = Q := by
  obtain ⟨b,t⟩ := owner_spec hd M p K z
  exact block_unique b q (valid_cell b).1 (valid_cell q).1 t m

end Orient.Rec.Fibre
