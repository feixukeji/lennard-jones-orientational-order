import Order.PinGradient

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
  (G : Net b p y l a.analytic)

theorem active_step (hl : 0 < l) (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (i : Fin G.ext.layout.free) (hi : i ∈ G.ext.active) (k : Fin 6) :
    ∃ v, (G.fans i).v k =
      p.wrap (G.ext.layout.lift (G.fans.back (i,k)).1) + p.shift v := by
  obtain ⟨j,v,hv⟩ := lift_labels ((G.fans i).mem k)
  rw [add_comm] at hv
  cases j with
  | inl j =>
    change (G.fans i).v k = p.wrap (G.ext.layout.pin j) + p.shift v at hv
    have pin : p.wrap (G.ext.layout.pin j) ∈ G.ext.layout.K := by
      rw [G.ext.fixed]
      exact mem_image_of_mem _ (mem_univ j)
    have far := G.ext.pin_distance ok i hi _ pin
    rw [p.sep_symm,← p.sep_wrap,p.wrap_of_mem (p.wrap_spec (G.ext.layout.pin j)).1,
      ← p.sep_shift _ _ v 0,p.shift_zero,add_zero,← hv] at far
    have dist := (p.sep_le_norm _ _).trans ((G.fans i).spoke k).2
    have two : (2:ℝ) ≤ a.buffer := by exact_mod_cast buf
    exact (far.not_ge (dist.trans (mul_le_mul_of_nonneg_right (by linarith only [two]) hl.le))).elim
  | inr j =>
    obtain ⟨t,opp⟩ := G.fans.interior (i,k) j v hv
    rw [G.fans.back_eq G.frame.labels opp]
    exact ⟨v,hv⟩

theorem pin_hit (hl : 0 < l) (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed + b.free)
    (i : Fin G.ext.layout.free) (hi : i ∈ G.ext.active) (j : Fin b.fixed)
    (near : sepDist p (G.ext.layout.lift i) (b.pin j) < 13/10*l) :
    ∃ k : Fin 6, (G.fans.back (i,k)).1 ∉ G.ext.active := by
  rw [p.sep_symm,← p.sep_wrap] at near
  obtain ⟨v,hv⟩ := p.sep_approx near
  let z := p.wrap (b.pin j) + p.shift v
  have hz : p.wrap z = p.wrap (b.pin j) := by
    unfold z
    rw [wrap_add,p.wrap_of_mem (p.wrap_spec _).1]
  have distinct (r : Fin G.ext.layout.free) (hr : r ∈ G.ext.active) :
      p.wrap z ≠ p.wrap (G.ext.layout.lift r) := by
    obtain ⟨m,_,rfl⟩ := mem_image.mp hr
    rw [hz,G.ext.positions]
    intro eq
    have bad : (Sum.inl j : Root.Labels b) = .inr m :=
      labels_injective card (Prod.ext eq rfl)
    contradiction
  have nz : z ≠ p.wrap (G.ext.layout.lift i) := by
    intro eq
    exact distinct i hi ((congrArg p.wrap eq).trans (p.wrap_of_mem (p.wrap_spec _).1))
  have mem : z ∈ lifted G.ext.layout p G.ext.layout.lift := by
    have pin : b.pin j ∈ lifted b p y :=
      (lift_shift p _ _ 0).mp (Root.vertex_shift b p y (.inl j) 0)
    obtain ⟨r,hr⟩ := (p.wrap_spec (b.pin j)).2
    rw [hr] at pin
    rw [lifted,G.ext.same]
    exact (lift_shift p _ _ v).mpr ((lift_shift p _ _ r).mp pin)
  have dist : ‖z - p.wrap (G.ext.layout.lift i)‖ ≤ 13/10*l := by
    unfold z
    rw [add_sub_right_comm]
    exact hv.le
  obtain ⟨k,hk⟩ := (G.fans i).covers z mem ⟨nz,dist⟩
  refine ⟨k,fun active => distinct _ active ?_⟩
  obtain ⟨t,ht⟩ := G.active_step hl buf ok i hi k
  rw [← hk,ht,wrap_add,p.wrap_of_mem (p.wrap_spec _).1]

end Orient.Vib.Pinned.Net
