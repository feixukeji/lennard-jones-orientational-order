import Order.DepthScale

/-! Transport of a column in the common chart. The initial orientation
is arbitrary. Changing the first spoke rotates both the translations
and the column by the same lattice symmetry. -/
noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete

lemma direction_add {b : Record} (a : Fin b.free → ℝ) (s : Spoke b) (j : Fin 6) :
    Fans.direction a (adjust b j s) = (symmetry j false).Q (Fans.direction a s) := by
  apply (rotP (a s.1)).injective
  have rot (t) (x) := symmetry_rot j false t x
  simp only [signed,Bool.false_eq_true,↓reduceIte] at rot
  change rotP (a s.1) ((rotP (a s.1)).symm (pt (eu (s.2+j)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,← rot,Fans.direction,
    LinearIsometryEquiv.apply_symm_apply,symmetry_eu]
  simp [indexDir,add_comm]

lemma stride_single {b : Record} {p : Period} {y : b.Space} {l : ℝ} {f : Fans b p y l}
    (g : MovingFrame f) (k : Fin 6) : move g (eu k) = stride g k := by
  have len : hex (eu k) = 1 := Rigid.hex_one.mpr ⟨k,rfl⟩
  have dir : pathDir (eu k) 0 = k := by
    apply Rec.Fibre.eu_inj
    simpa only [len,pointAt,sum_range_one] using finish (eu k)
  rw [move,len,steps,dir]
  rfl

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma translate (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (s : G.Sites)
    (h : 2 ≤ G.width s) : FlatAt G.frame (12*G.width s) s := by
  obtain ⟨c,⟨d⟩⟩ := G.width_flat hl hq tc fixed s h
  exact disc_flat d G.frame (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.width s)]) s.2

lemma change_axis (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (s : G.Sites)
    (h : 2 ≤ G.width s) (j : Fin 6) (v : Lattice) (m : hex v ≤ 12*G.width s) :
    move G.frame v (adjust G.ext.layout j s) =
      adjust G.ext.layout j (move G.frame (turn j false v) s) := by
  obtain ⟨c,⟨d⟩⟩ := G.width_flat hl hq tc fixed s h
  let a := s.2+d.angle 0
  have root : d.directed 0 a = s := by simp [a,DiscFrame.directed,d.origin]
  have add (u) : d.directed u (a+j) = adjust G.ext.layout j (d.directed u a) := by
    refine Prod.ext rfl ?_
    change a+j-d.angle u = a-d.angle u+j
    abel
  have r : ‖pt 0‖ + (hex v:ℝ) ≤ 3/5*(64*G.width s) := by
    rw [pt,triPoint_zero,norm_zero,zero_add]
    have upper : (hex v:ℝ) ≤ 12*G.width s := by exact_mod_cast m
    linarith only [upper,Nat.cast_nonneg (α := ℝ) (G.width s)]
  have left := (disc_path d G.frame 0 (a+j) v r).1
  have right := (disc_path d G.frame 0 a (turn j false v) (by rwa [Rec.Fibre.turn_hex])).1
  rw [add,root,add] at left
  rw [root,Rec.Fibre.turn_turn] at right
  rw [left,right]

lemma step_column (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (s : G.Sites)
    (h : 2 ≤ G.width s) (v : Lattice) (m : hex v ≤ 5*G.width s) :
    offset G.frame s (v+eu 0) - offset G.frame s v = G.fans.step (move G.frame v s) := by
  obtain ⟨c,⟨d⟩⟩ := G.width_flat hl hq tc fixed s h
  let a := s.2+d.angle 0
  have root : d.directed 0 a = s := by simp [a,DiscFrame.directed,d.origin]
  have room {w} (mw : hex w ≤ 6*G.width s) :
      ‖pt 0‖ + (hex w:ℝ) ≤ 3/5*(64*G.width s) := by
    rw [pt,triPoint_zero,norm_zero,zero_add]
    have upper : (hex w:ℝ) ≤ 6*G.width s := by exact_mod_cast mw
    linarith only [upper,Nat.cast_nonneg (α := ℝ) (G.width s)]
  have rv := room (w := v) (by omega)
  have w : hex (v+eu 0) ≤ 6*G.width s := by
    have hh := Rec.Fibre.hex_add v (eu 0)
    rw [show hex (eu 0) = 1 by decide] at hh
    omega
  have p := (disc_path d G.frame 0 a (v+eu 0) (room w)).2
  obtain ⟨mv,ov⟩ := disc_path d G.frame 0 a v rv
  rw [root,Rec.Fibre.turn_add,Rec.Fibre.turn_eu,add_zero,← add_assoc] at p
  rw [root] at mv ov
  have inD : ‖pt (0+turn a false v)‖ ≤ 3/5*(64*G.width s) := by
    rw [zero_add,← symmetry_index,LatticeSymmetry.comm,LinearIsometryEquiv.norm_map]
    exact (Rec.Fibre.Mesh.point_hex _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans rv)
  rw [p,ov,mv,d.step _ inD,sub_sub_sub_cancel_right]

end Net
end Orient.Vib.Pinned
