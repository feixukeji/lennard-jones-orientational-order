import Order.PatchTransport

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {N : ℕ}
  {i : Fin b.free} {c : AtRoot p b y l u i} {f : Fans b p y l}
  (d : DiscFrame c f) (g : MovingFrame f)

private lemma disc_from_root (h : 3*(N:ℝ) ≤ 3/5*u) (j : Fin 6)
    {v : Lattice} (hv : hex v ≤ N) :
    let a := j + d.angle 0
    let z := turn a false v
    move g v (i,j) = d.directed z a ∧
      offset g (i,j) v = c.atIndex z - c.atIndex 0 ∧ ‖pt z‖ ≤ (N:ℝ) := by
  intro a z
  have first : d.directed 0 a = (i,j) := by simp [DiscFrame.directed, a, d.origin]
  have room : ‖pt 0‖ + (hex v:ℝ) ≤ 3/5*u := by
    rw [pt, triPoint_zero, norm_zero, zero_add]
    exact (Nat.cast_le.mpr hv).trans (by linarith only [h, Nat.cast_nonneg (α := ℝ) N])
  obtain ⟨mv,off⟩ := disc_path d g 0 a v room
  rw [zero_add, first] at mv off
  refine ⟨mv, off, (Rec.Fibre.Mesh.point_hex z).trans (Nat.cast_le.mpr ?_)⟩
  unfold z
  rwa [Rec.Fibre.turn_hex]

include d in
theorem disc_flat (h : 3*(N:ℝ) ≤ 3/5*u) (j : Fin 6) :
    FlatAt g N (i,j) := by
  intro v w hv hw
  let a := j + d.angle 0
  obtain ⟨mv,ov,dist⟩ := disc_from_root d g h j hv
  obtain ⟨mw,ow,_⟩ := disc_from_root d g h j hw
  have len : hex (w-v) ≤ 2*N := by
    rw [sub_eq_add_neg, two_mul]
    exact (Rec.Fibre.hex_add _ _).trans (Nat.add_le_add hw ((hex_neg v).trans_le hv))
  have room : ‖pt (turn a false v)‖ + (hex (w-v):ℝ) ≤ 3/5*u := by
    have bound : (hex (w-v):ℝ) ≤ 2*N := by exact_mod_cast len
    exact (add_le_add dist bound).trans (by linarith only [h])
  obtain ⟨step,off⟩ := disc_path d g (turn a false v) a (w-v) room
  rw [← Rec.Fibre.turn_add, add_sub_cancel] at step off
  rw [mv, mw, ow, ov, sub_sub_sub_cancel_right]
  exact ⟨step,off⟩

include d in
theorem disc_fit {ε : ℝ} (hl : 0 < l) (hi : l ≤ 1) (hu : 0 < u)
    (h : 3*(N:ℝ) ≤ 3/5*u)
    (tight : ∀ z ∈ disc (p.lift (points (b.placed p y))) (y i) l u,
      ‖triPoint 1 (c.index z) - rotP c.angle (units l (y i) z)‖ ≤ u/ε)
    (j : Fin 6) : ∃ θ, Fitted g N (u/ε) (i,j) θ := by
  let a := j + d.angle 0
  obtain ⟨t,ht⟩ := spin_angle a
  refine ⟨t+c.angle, fun v hv => ?_⟩
  let w := turn a false v
  obtain ⟨_,off,dist⟩ := disc_from_root d g h j hv
  have room : ‖pt w‖ ≤ 9/10*u := dist.trans (by linarith only [h, hu])
  obtain ⟨mem,idx⟩ := c.image (a := w) room
  have err := tight _ mem
  rw [idx] at err
  have link : pt w = (symmetry a false).Q (pt v) := by
    unfold w
    rw [← symmetry_index, LatticeSymmetry.comm]
  have scale : offset g (i,j) v = l • units l (y i) (c.atIndex w) := by
    rw [off, chart_origin hl hu c, units, smul_inv_smul₀ hl.ne']
  rw [scale, pt_scale, turn_comp, map_smul, map_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hl.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) hi).trans ?_
  rw [ht, ← (symmetry a false).Q.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
    ← link, norm_sub_rev]
  exact err

end Orient.Vib.Pinned
