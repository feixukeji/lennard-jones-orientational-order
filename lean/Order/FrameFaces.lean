import Order.DepthScale
import Order.DiscStrain

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete Rec.Fibre Mesh

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def latticePatch (s : G.Sites) : Patch := fun v => l⁻¹ • offset G.frame s v

theorem lattice_strain (hl : 0 < l) (hq : q ≤ 1/100) (tc : DiscCoverage q)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (s : G.Sites) (h : 2 ≤ G.width s) :
    faceSum (5*G.width s) (latticePatch G s) strain ≤ 288*G.nearby s := by
  obtain ⟨c,⟨d⟩⟩ := G.width_flat hl hq tc fixed s h
  let n := G.width s
  let a := s.2 + d.angle 0
  have first : d.directed 0 a = s := by simp [DiscFrame.directed, a, d.origin]
  have size (v : Lattice) (hv : hex v ≤ 12*n) : (hex v:ℝ) ≤ 3/5*(64*(n:ℝ)) := by
    have le : (hex v:ℝ) ≤ 12*(n:ℝ) := by exact_mod_cast hv
    linarith only [le, Nat.cast_nonneg (α := ℝ) n]
  have path (v : Lattice) (hv : hex v ≤ 12*n) :
      latticePatch G s v = Mesh.sample c.atIndex l a false v - l⁻¹ • c.atIndex 0 ∧
      move G.frame v s = d.directed (turn a false v) a := by
    obtain ⟨mv,off⟩ := disc_path d G.frame 0 a v (by
      rw [pt, triPoint_zero, norm_zero, zero_add]
      exact size v hv)
    rw [zero_add, first] at mv off
    refine ⟨?_, mv⟩
    rw [latticePatch, off, smul_sub]
    rfl
  have bound (v : Lattice) (hv : hex v < 12*n) :
      strain (Mesh.face (latticePatch G s) v) ≤ 144*G.costAt (move G.frame v s) ∧
      strain (reverseFace (latticePatch G s) v) ≤ 144*G.costAt (move G.frame v s) := by
    have inside : ‖pt (turn a false v)‖ ≤ 3/5*(64*(n:ℝ)) := by
      rw [← symmetry_index, LatticeSymmetry.comm, LinearIsometryEquiv.norm_map]
      exact (point_hex v).trans (size v hv.le)
    have defect := d.defect hl (fun i => (G.tol i).trans hq) _ inside
    have adj (w : Lattice) (hw : hex w = 1) :
        hex (v+w) ≤ 12*n ∧ hex (v-w) ≤ 12*n := by
      rw [sub_eq_add_neg]
      exact ⟨(hex_add _ _).trans (by rwa [hw]), (hex_add _ _).trans (by rwa [hex_neg, hw])⟩
    obtain ⟨east,west⟩ := adj (1,0) (by decide)
    obtain ⟨north,south⟩ := adj (0,1) (by decide)
    rw [Net.costAt, (path v hv.le).2]
    simp only [Mesh.face, reverseFace, (path v hv.le).1, (path _ east).1, (path _ north).1,
      (path _ west).1, (path _ south).1, sub_sub_sub_cancel_right]
    exact ⟨strain_low hl defect, strain_high hl defect⟩
  let S := Mesh.square (2*(5*n)+1)
  let low (i : ℕ × ℕ) := Mesh.origin (5*n) + lo i.1 i.2
  let high (i : ℕ × ℕ) := Mesh.origin (5*n) + hi i.1 i.2
  have room (i) (mi : i ∈ S) : hex (low i) < 12*n ∧ hex (high i) < 12*n := by
    change 2 ≤ n at h
    simp only [S, Mesh.square, mem_product, mem_range] at mi
    simp only [low, high, hex, rad, Mesh.origin, lo, hi, Prod.fst_add, Prod.snd_add]
    omega
  have il : Function.Injective low := fun i j eq => by simpa [low, lo, Prod.ext_iff] using eq
  have ih : Function.Injective high := fun i j eq => by simpa [high, hi, Prod.ext_iff] using eq
  have charge (F : ℕ × ℕ → Lattice) (inj : Function.Injective F)
      (mem : ∀ i ∈ S, hex (F i) < 12*n) :
      (∑ i ∈ S, G.costAt (move G.frame (F i) s)) ≤ G.nearby s := by
    unfold Net.nearby
    exact sum_le_sum_of_injOn F inj.injOn
      (image_subset_iff.mpr fun i mi => in_ball.mpr (mem i mi).le)
      (fun _ _ => le_rfl) (fun _ _ _ => G.cost_nn _)
  unfold faceSum sumFaces
  calc
    _ ≤ ∑ i ∈ S, (144*G.costAt (move G.frame (low i) s) +
        144*G.costAt (move G.frame (high i) s)) := by
      refine sum_le_sum fun i mi => ?_
      rw [face_window, reverse_window]
      exact add_le_add (bound _ (room i mi).1).1 (bound _ (room i mi).2).2
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [charge low il (fun i mi => (room i mi).1),
        charge high ih (fun i mi => (room i mi).2)]

end Orient.Vib.Pinned
