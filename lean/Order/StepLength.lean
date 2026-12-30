import Order.SpokeMove

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ}
    {f : Fans b p y l} (g : MovingFrame f)

lemma move_dist (hl : 0 < l) (s : Spoke b) (v : Lattice) :
    sepDist p (y s.1) (y (move g v s).1) ≤ 2*hex v*l := by
  have back (e : Spoke b) : sepDist p (y e.1) (y (f.back e).1) ≤ 2*l := by
    by_cases h : ∃ a, f.Opposite e a
    · obtain ⟨a,opp⟩ := h
      obtain ⟨t,eq⟩ := opp.2
      rw [f.back_eq g.labels opp, p.sep_symm, ← p.sep_wrap, ← p.sep_shift _ _ t 0,
        p.shift_zero, add_zero, ← eq]
      exact (p.sep_le_norm _ _).trans (((f e.1).spoke e.2).2.trans (by linarith))
    rw [Fans.back, dite_eq_right h, p.sep_self]
    positivity
  have step (e : Spoke b) (k : Fin 6) :
      sepDist p (y e.1) (y (stride g k e).1) ≤ 2*l := back (adjust b k e)
  have walk (n : ℕ) : sepDist p (y s.1) (y (steps g v n s).1) ≤ 2*n*l := by
    induction n with
    | zero => simp [steps]
    | succ n ih =>
      rw [steps, Equiv.trans_apply, Nat.cast_succ]
      refine (p.sep_triangle _ (y (steps g v n s).1) _).trans ?_
      exact (add_le_add ih (step _ _)).trans_eq (by ring)
  exact walk (hex v)

def closeSite (N : ℕ) (p : Period) {b : Record} (y : b.Space) (l : ℝ)
    (I : Finset (Fin b.free)) (j : Fin b.free) :=
  ∃ i ∈ I, sepDist p (y j) (y i) ≤ 8*N*l

lemma both_close (hl : 0 < l) {N : ℕ} (I : Finset (Fin b.free)) (s : Spoke b)
    {v w : Lattice} (hv : hex v ≤ N) (hw : hex w ≤ N)
    (h : (move g v s).1 ∈ I ∨ (move g w s).1 ∈ I ∨ (move g (w-v) (move g v s)).1 ∈ I) :
    closeSite N p y l I s.1 ∧ closeSite N p y l I (move g v s).1 := by
  have travel (e : Spoke b) {z : Lattice} {n : ℕ} (hz : hex z ≤ n) :
      sepDist p (y e.1) (y (move g z e).1) ≤ 2*n*l := by
    refine (move_dist g hl e z).trans ?_
    gcongr
  have sv := travel s hv
  have near : ∃ i ∈ I, sepDist p (y (move g v s).1) (y i) ≤ 4*N*l := by
    rcases h with h | h | h
    · exact ⟨_, h, by rw [p.sep_self]; positivity⟩
    · refine ⟨_, h, (p.sep_triangle _ (y s.1) _).trans ?_⟩
      rw [p.sep_symm _ (y s.1)]
      exact (add_le_add sv (travel s hw)).trans_eq (by ring)
    · have neg : hex (-v) = hex v := by
        simp only [hex, rad, Prod.fst_neg, Prod.snd_neg]
        omega
      have diff : hex (w-v) ≤ 2*N := by
        rw [sub_eq_add_neg, two_mul]
        exact (Rec.Fibre.hex_add _ _).trans (Nat.add_le_add hw (neg.trans_le hv))
      refine ⟨_, h, (travel (move g v s) diff).trans_eq ?_⟩
      push_cast
      ring
  obtain ⟨i,hi,dist⟩ := near
  have nn : 0 ≤ (N:ℝ)*l := by positivity
  refine ⟨⟨i, hi, (p.sep_triangle _ (y (move g v s).1) _).trans ?_⟩, ⟨i, hi, ?_⟩⟩
  · linarith only [sv, dist, nn]
  linarith only [dist, nn]

end Orient.Vib.Pinned
