import Order.CellGrid

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def cornerAt (p : Period) (l : ℕ) (z : Board l) :=
  (((z.1.val:ℝ)+1)/2^l) • p.shift (1,0) + (((z.2.val:ℝ)+1)/2^l) • p.shift (0,1)

def meets (p : Period) (Q : Cell) (y : Plane) :=
  gauge p (liftAt p (ctr p Q) y-ctr p Q) ≤ width p Q/2

open LJ.Local in
private lemma corner_coords (p : Period) (l : ℕ) (z : Board l) :
    p.u (cornerAt p l z) = ((z.1.val:ℝ)+1)/2^l * p.L ∧
    p.v (cornerAt p l z) = ((z.2.val:ℝ)+1)/2^l * p.L := by
  have ht : Real.sqrt 3 ≠ 0 := by positivity
  simp [cornerAt,Period.u,Period.v,Period.shift,triPoint]
  constructor <;> field_simp
  all_goals ring

-- Choose the lift of the corner on the closed unit interval of either incident cell.
private lemma corner_index {N : ℕ} [NeZero N] {a b : ZMod N} (adj : b = a ∨ b = a+1) :
    ∃ k : ℤ, (b.val:ℝ) ≤ a.val+1+k*N ∧ (a.val:ℝ)+1+k*N ≤ b.val+1 := by
  rcases adj with rfl | rfl
  · exact ⟨0,by simp⟩
  have v : (a+1).val = (a.val+1) % N := by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  let d := (a.val+1)/N
  have e : ((a+1).val:ℝ) + N*(d:ℝ) = a.val+1 := by
    rw [v]
    exact_mod_cast Nat.mod_add_div (a.val+1) N
  refine ⟨-(d:ℤ),?_⟩
  push_cast
  constructor <;> linarith

private lemma corner_axis {l : ℕ} {Q : Cell} (p : Period) (le : Q.1 ≤ l)
    {a b : ZMod (2^l)} (adj : b = a ∨ b = a+1) (n : ℕ)
    (lo : n*span l Q ≤ b.val) (hi : b.val < n*span l Q + span l Q) :
    ∃ k : ℤ, |((a.val:ℝ)+1)/2^l*p.L + k*p.L - ((n:ℝ)+1/2)/2^Q.1*p.L| ≤ width p Q/2 := by
  obtain ⟨k,h₁,h₂⟩ := corner_index adj
  push_cast at h₁ h₂
  have lower := (show (n:ℝ)*span l Q ≤ b.val by exact_mod_cast lo).trans h₁
  have upper := h₂.trans (show (b.val:ℝ)+1 ≤ n*span l Q + (span l Q:ℝ) by
    exact_mod_cast Nat.succ_le_of_lt hi)
  have scale : (2:ℝ)^l = 2^Q.1 * (span l Q:ℝ) := by exact_mod_cast (span_eq le).symm
  have hs : (0:ℝ) < span l Q := by exact_mod_cast span_pos l Q
  have hl := p.pos
  refine ⟨k,?_⟩
  rw [scale] at lower upper
  rw [scale,abs_le,width]
  constructor <;> field_simp <;> linarith only [lower,upper]

theorem block_corner {l : ℕ} {Q : Cell} (p : Period) (z : Board l) (le : Q.1 ≤ l)
    (m : blockAt l Q z ∨ blockAt l Q (East z) ∨ blockAt l Q (North z) ∨
      blockAt l Q (North (East z))) :
    meets p Q (cornerAt p l z) := by
  obtain ⟨w,hw,hu,hv⟩ : ∃ w : Board l, blockAt l Q w ∧
      (w.1 = z.1 ∨ w.1 = z.1+1) ∧ (w.2 = z.2 ∨ w.2 = z.2+1) := by
    rcases m with h | h | h | h
    · exact ⟨z,h,.inl rfl,.inl rfl⟩
    · exact ⟨East z,h,.inr rfl,.inl rfl⟩
    · exact ⟨North z,h,.inl rfl,.inr rfl⟩
    · exact ⟨North (East z),h,.inr rfl,.inr rfl⟩
  obtain ⟨u₁,u₂,v₁,v₂⟩ := blockAt_iff.mp hw
  obtain ⟨i,hi⟩ := corner_axis p le hu Q.2.1 u₁ u₂
  obtain ⟨j,hj⟩ := corner_axis p le hv Q.2.2 v₁ v₂
  refine (nearest p (cornerAt p l z) (ctr p Q) (i,j)).trans ?_
  change max |p.u _| |p.v _| ≤ _
  rw [(p.uv_sub _ _).1,(p.uv_sub _ _).2,(p.uv_shift _ _).1,(p.uv_shift _ _).2,
    (corner_coords _ _ _).1,(corner_coords _ _ _).2,(ctr_coords _ _).1,(ctr_coords _ _).2]
  exact max_le hi hj

end Orient.Rec.Fibre
