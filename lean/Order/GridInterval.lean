import Order.CellGrid

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def projection (l : ℕ) (Q : Cell) (axis : Bool) :=
  if axis then (startAt l Q).2 else (startAt l Q).1

def endpointGap (l : ℕ) (Q B : Cell) (axis : Bool) (i : ℤ) : ℤ :=
  2 * ((projection l B axis : ℤ) - projection l Q axis + i * (2:ℤ)^l)
    + span l B - span l Q

private lemma interval_indices {q b s t d : ℤ} (hs : 0 < s) (ht : 0 < t)
    (gap : d = 2 * (b - q) + t - s) (touch : |d| ≤ s + t) :
    ∃ z : ℤ, ∃ u v : Bool,
      (if u then z + 1 else z) ∈ Ico q (q + s) ∧
      (if v then z + 1 else z) ∈ Ico b (b + t) ∧
      (|d| < s + t → u = v) := by
  rw [abs_le] at touch
  by_cases right : q + s = b
  · refine ⟨b - 1, false, true, ?_⟩
    simp [abs_lt]
    omega
  by_cases left : b + t = q
  · refine ⟨q - 1, true, false, ?_⟩
    simp [abs_lt]
    omega
  refine ⟨max q b, false, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, mem_Ico, implies_true, and_true]
  omega

private lemma reduce_index {N q s : ℕ} [NeZero N] {z : ℤ} (i : ℤ) (bound : q + s ≤ N)
    (hit : z ∈ Ico ((q : ℤ) + i * N) (q + i * N + s)) :
    (z : ZMod N).val ∈ Ico q (q + s) := by
  rw [mem_Ico] at hit ⊢
  have val : ((z : ZMod N).val : ℤ) = z - i * N := by
    rw [ZMod.val_intCast, show z % (N : ℤ) = (z - i * N + i * N) % N by rw [sub_add_cancel],
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem integer_contact {l : ℕ} {Q B : Cell} {i : Lattice}
    (x : |endpointGap l Q B false i.1| ≤ (span l Q : ℤ) + span l B)
    (y : |endpointGap l Q B true i.2| ≤ (span l Q : ℤ) + span l B)
    (hq : ∀ a, projection l Q a + span l Q ≤ 2^l)
    (hb : ∀ a, projection l B a + span l B ≤ 2^l) :
    ∃ z : Board l, ∃ u v : Bool × Bool,
      let pos := fun t : Bool × Bool => if t.2 then North (if t.1 then East z else z)
        else if t.1 then East z else z
      blockAt l Q (pos u) ∧ blockAt l B (pos v) ∧
      (|endpointGap l Q B false i.1| < (span l Q : ℤ) + span l B → u.1 = v.1) ∧
      (|endpointGap l Q B true i.2| < (span l Q : ℤ) + span l B → u.2 = v.2) := by
  have axis (a : Bool) (j : ℤ)
      (touch : |endpointGap l Q B a j| ≤ (span l Q : ℤ) + span l B) :
      ∃ z : ZMod (2^l), ∃ u v : Bool,
        (if u then z + 1 else z).val ∈ Ico (projection l Q a) (projection l Q a + span l Q) ∧
        (if v then z + 1 else z).val ∈ Ico (projection l B a) (projection l B a + span l B) ∧
        (|endpointGap l Q B a j| < (span l Q : ℤ) + span l B → u = v) := by
    obtain ⟨z, u, v, hu, hv, eq⟩ := interval_indices
      (q := projection l Q a) (b := (projection l B a : ℤ) + j * ((2^l : ℕ) : ℤ))
      (Int.natCast_pos.mpr (span_pos l Q)) (Int.natCast_pos.mpr (span_pos l B))
      (by unfold endpointGap; push_cast; ring) touch
    have qu := reduce_index (z := if u then z + 1 else z) 0 (hq a) (by simpa using hu)
    have bv := reduce_index j (hb a) hv
    refine ⟨z, u, v, ?_, ?_, eq⟩
    · simpa only [apply_ite (Int.cast : ℤ → ZMod (2^l)), Int.cast_add, Int.cast_one] using qu
    · simpa only [apply_ite (Int.cast : ℤ → ZMod (2^l)), Int.cast_add, Int.cast_one] using bv
  obtain ⟨zx, ux, vx, qx, bx, ex⟩ := axis false i.1 x
  obtain ⟨zy, uy, vy, qy, by', ey⟩ := axis true i.2 y
  let z : Board l := (zx, zy)
  have pos (a b : Bool) :
      (if b then North (if a then East z else z) else if a then East z else z) =
        (if a then zx + 1 else zx, if b then zy + 1 else zy) := by
    cases a <;> cases b <;> rfl
  refine ⟨z, (ux, uy), (vx, vy), ?_⟩
  dsimp only
  rw [pos, pos, blockAt_iff, blockAt_iff]
  exact ⟨⟨qx.1, qx.2, qy.1, qy.2⟩, ⟨bx.1, bx.2, by'.1, by'.2⟩, ex, ey⟩

end Orient.Rec.Fibre
