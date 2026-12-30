import Order.GridScale

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Concrete Code

def insideSquare (a : Lattice) (s : ℕ) (v : Lattice) :=
  a.1 ≤ v.1 ∧ v.1 ≤ a.1+s ∧ a.2 ≤ v.2 ∧ v.2 ≤ a.2+s

def fitsSquare (a : Lattice) (s : ℕ) (b : Lattice) (n : ℕ) :=
  b.1 ≤ a.1 ∧ a.1+s ≤ b.1+n ∧ b.2 ≤ a.2 ∧ a.2+s ≤ b.2+n

-- Put the two opposite corners on the lines of coordinate sum ±m relative to a.
private lemma common_corner (a b : Lattice) (m : ℕ) (h : hd (b - a) ≤ m) :
    ∃ c : Lattice, c.1 + c.2 = a.1 + a.2 - m ∧
      insideSquare c m a ∧ insideSquare c m b := by
  simp only [hd, Prod.fst_sub, Prod.snd_sub, max_le_iff] at h
  let x := max (-(m : ℤ)) (max (b.1 - a.1 - m) (-(m : ℤ) - (b.2 - a.2)))
  refine ⟨(a.1 + x, a.2 - m - x), ?_⟩
  simp only [insideSquare, x]
  omega

theorem enclosing_square {u : ℝ} {a b : Lattice} {s t : ℕ} {z : Plane}
    (hu : 10000 ≤ u) (hs : 0 < s) (hs' : (s:ℝ) ≤ u/100) (ht : (t:ℝ) ≤ u/100)
    (ha : ‖triPoint 1 a-z‖ ≤ 2) (hb : ‖triPoint 1 b-z‖ ≤ 1.04*u) :
    ∃ c n, 0 < n ∧ fitsSquare a s c n ∧ fitsSquare b t c n ∧
      ∀ v, insideSquare c n v → ‖triPoint 1 v-z‖ ≤ 1.4*u := by
  let m := hd (b - a)
  have hm : (m : ℝ) ≤ 1.24 * u := by
    have lower := hd_le_norm_ev (b - a)
    unfold ev at lower
    rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at lower
    have dist : Real.sqrt 3 / 2 * m ≤ ‖triPoint 1 (b - a)‖ := by
      apply le_of_mul_le_mul_left _ aLJ_pos
      unfold m
      linarith only [lower]
    rw [← triPoint_sub] at dist
    have bound := dist.trans (norm_sub_le_norm_sub_add_norm_sub _ z _)
    rw [norm_sub_rev z] at bound
    have root : 1.7 ≤ Real.sqrt 3 :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by positivity)
    linarith only [hu, ha, hb, bound, mul_le_mul_of_nonneg_right root (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨c, diag, ca, cb⟩ := common_corner a b m le_rfl
  let k := max s t
  have sk : s ≤ k := le_max_left _ _
  have tk : t ≤ k := le_max_right _ _
  have hk : (k : ℝ) ≤ u / 100 := by
    unfold k
    rw [Nat.cast_max]
    exact max_le hs' ht
  unfold insideSquare at ca cb
  refine ⟨c, m + k, by omega, ?_, ?_, ?_⟩
  · unfold fitsSquare; omega
  · unfold fitsSquare; omega
  intro v hv
  have radius : hd (v - a) ≤ m + 2 * k := by
    unfold insideSquare at hv
    simp only [hd, Prod.fst_sub, Prod.snd_sub, max_le_iff]
    omega
  have upper := norm_ev_le_hd (v - a)
  unfold ev at upper
  rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at upper
  have bound := (le_of_mul_le_mul_left upper aLJ_pos).trans (Nat.cast_le.mpr radius)
  push_cast at bound
  refine (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 a) _).trans ?_
  rw [triPoint_sub]
  linarith only [bound, hm, hk, ha, hu]

end Orient.Rec.Fibre.Mesh
