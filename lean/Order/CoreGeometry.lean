import Order.GraphCore

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q B : ℝ} (G : Net b p y l q)

theorem core_geometry (hl : 0 < l) (hb : 5 ≤ B) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) (hq : q ≤ 1/100)
    {k : ℕ} {s : G.Sites} (m : s ∈ G.core B k) (phys : Bool) :
    FlatAt G.frame (reachSize B k) s ∧
      Apart (l/2) (G.reference phys s) (insert 0 (offsets (B*2^k))) := by
  obtain ⟨c,⟨d⟩⟩ := G.core_chart hl hb tc fixed good hq m
  have room := reach_room hb k
  refine ⟨disc_flat d G.frame room s.2, ?_⟩
  cases phys
  · exact tri_apart (half_lt_self hl) _
  change Apart (l/2) (offset G.frame s) _
  let a := s.2 + d.angle 0
  let σ := (symmetry a false).σ
  have first : d.directed 0 a = s := by simp [DiscFrame.directed, a, d.origin]
  have size (v) (hv : v ∈ insert 0 (offsets (B*2^k))) :
      (hex v:ℝ) ≤ 3/5*discRadius B k := by
    refine (Nat.cast_le.mpr (reach_mem (by linarith : 0 ≤ B) hv)).trans ?_
    linarith only [room, Nat.cast_nonneg (α := ℝ) (reachSize B k)]
  have path (v) (hv : v ∈ insert 0 (offsets (B*2^k))) :
      offset G.frame s v = c.atIndex (σ v) - c.atIndex 0 := by
    have len : ‖pt 0‖ + (hex v:ℝ) ≤ 3/5*discRadius B k := by
      rw [pt, triPoint_zero, norm_zero, zero_add]
      exact size v hv
    simpa only [zero_add, first, σ, symmetry_index] using (disc_path d G.frame 0 a v len).2
  have inside (v) (hv : v ∈ insert 0 (offsets (B*2^k))) :
      ‖pt (σ v)‖ ≤ 3/5*discRadius B k := by
    unfold σ
    rw [LatticeSymmetry.comm, LinearIsometryEquiv.norm_map]
    exact (Rec.Fibre.Mesh.point_hex v).trans (size v hv)
  have cover : 3/5*discRadius B k ≤ 9/10*discRadius B k :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold discRadius; positivity)
  intro v hv w hw ne
  rw [path v hv, path w hw, sub_sub_sub_cancel_right]
  obtain ⟨mv,ev⟩ := c.image (a := σ v) ((inside v hv).trans cover)
  obtain ⟨mw,ew⟩ := c.image (a := σ w) ((inside w hw).trans cover)
  have distinct : c.atIndex (σ v) ≠ c.atIndex (σ w) :=
    fun e => ne (σ.injective (ev.symm.trans ((congrArg c.index e).trans ew)))
  by_contra! close
  have adj := (c.edges _ mw _ mv).mp ⟨distinct, by linarith only [close, hl]⟩
  rw [ev, ew] at adj
  obtain ⟨j,hj⟩ := Rigid.hex_one.mp adj
  have length (e : G.Sites) : l/2 < ‖G.fans.step e‖ := by
    have err : err l (G.fans.step e) ≤ 1/100 :=
      ((G.fans e.1).errors e.2).1.trans ((G.tol e.1).trans hq)
    linarith only [hl, (abs_le.mp (Rec.Fibre.err_len hl err)).1]
  have lower := length (d.directed (σ w) j)
  rw [d.step _ (inside w hw), ← hj, add_sub_cancel] at lower
  exact lower.not_ge close

end Orient.Vib.Pinned.Net
