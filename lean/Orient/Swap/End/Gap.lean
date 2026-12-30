import Orient.Swap.End.Frame

/-! The prescribed polygon and the reference period both leave a buffer
of width ηR/10.  Control is uniform in the prescribed exterior. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.End

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}
  {x y : Plane} {z : Plane} {d : ℝ}

lemma band_mem {R : ℕ} {P : ℕ → Prop} {w : Lattice} :
    w ∈ bandSet R P ↔ w ∈ Concrete.square (100*R) ∧ P (rad w) := Finset.mem_filter

lemma lift_wrap (h : ‖x-z‖ ≤ p.L/8) : liftAt p z (p.wrap x) = x := by
  obtain ⟨v,eq⟩ := wrap_lift p x
  exact (centered v (by rwa [← eq])).trans eq.symm

lemma away_wrap (h : ∀ v, d ≤ ‖y+p.shift v-x‖) : d ≤ sepDist p (p.wrap y) (p.wrap x) := by
  obtain ⟨i,hi⟩ := wrap_lift p x
  obtain ⟨k,hk⟩ := wrap_lift p y
  refine le_ciInf fun v => (h (v+i-k)).trans_eq ?_
  congr 1
  rw [shift_sub,shift_add,eq_sub_iff_add_eq.mpr hi.symm,eq_sub_iff_add_eq.mpr hk.symm]
  abel

namespace Context
variable (c : Context a U j p q ν)
include c

lemma edge_room (hx : coord a j p ν x ≤ 4.51*length (run a U) j)
    (w) (hw : w ∈ Concrete.boundary (5*a.R j)) :
    let Y := boundaryMap p ν
    ‖Y (Concrete.next w) - Y w‖ + width a j < ‖Y w-x‖ := by
  intro Y
  let l := (run a U).spacing j
  let N := length (run a U) j
  let T := motion (a.R j) l p ν
  have h : 0 < 5*a.R j := by have := c.Rpos; omega
  have near (u) (hu : u ∈ Concrete.boundary (5*a.R j)) :
      ‖Y u-T u‖ ≤ 2*(N/1000) := (boundary_view c.toBandSize c.num c.test c.positive).2 u hu
  obtain ⟨i,hi⟩ := next_spoke w
  have edge : ‖T (Concrete.next w)-T w‖ = l := by
    rw [hi,motion_dist,add_sub_cancel_left]
    simpa only [basis,LinearIsometryEquiv.norm_map] using basis_norm c.pos 0 i
  have exact' : coord a j p ν (T w) = 5*N := by
    rw [coord,rho_motion c.pos,boundary_iff.mp hw,Nat.cast_mul,Nat.cast_ofNat]
    change l*(5*a.R j) = 5*(l*a.R j)
    ring
  have g : coord a j p ν (T w) ≤ coord a j p ν x + 2*‖T w-x‖ := rho_le ..
  have g₁ := near w hw
  rw [norm_sub_rev] at g₁
  have b := norm_sub_le_norm_sub_add_norm_sub (Y (Concrete.next w)) (T (Concrete.next w)) (Y w)
  have b' := norm_sub_le_norm_sub_add_norm_sub (T (Concrete.next w)) (T w) (Y w)
  have u : l ≤ N/1000 := c.unit
  change coord a j p ν x ≤ 4.51*N at hx
  linarith [norm_sub_le_norm_sub_add_norm_sub (T w) (Y w) x,near _ (next_step h hw).1,
    show 0 < N from c.lp,show width a j ≤ N/40 from c.bounds.2]

lemma far_fixed (hx : ‖x-centre (a.R j) p ν‖ ≤ 9*length (run a U) j)
    (low : coord a j p ν x ≤ 4.51*length (run a U) j)
    (inside' : p.wrap x ∈ polygon a j p ν)
    (out : y ∈ p.domain ∧ y ∉ polygon a j p ν) :
    width a j ≤ sepDist p y (p.wrap x) := by
  have bound : ‖x-ν.1‖ + width a j ≤ p.L/8 := by
    have a₁ := (boundary_view c.toBandSize c.num c.test c.positive).1
    rw [norm_sub_rev] at a₁
    have a₂ := mul_le_mul_of_nonneg_right c.upper (Nat.cast_nonneg (α := ℝ) (a.R j))
    have hw := c.bounds.2
    change width a j ≤ (run a U).spacing j * a.R j/40 at hw
    change _ ≤ 9*((run a U).spacing j*a.R j) at hx
    linarith [(period_bounds c.num c.scale c.hp).2.2.2.1,
      norm_sub_le_norm_sub_add_norm_sub x (centre (a.R j) p ν) ν.1,
      mul_nonneg c.pos.le (Nat.cast_nonneg (α := ℝ) (a.R j)),c.hr]
  have hi : inside (5*a.R j) (boundaryMap p ν) x := by
    have h := inside'.2
    rw [lift_wrap (by linarith [c.bounds.1,c.η] : ‖x-ν.1‖ ≤ p.L/8)] at h
    exact h
  conv_rhs => arg 2; rw [← wrap_id out.1]
  apply away_wrap
  intro v
  by_contra! bad
  have eq := centered (p := p) (x := y) (z := ν.1) v (by
    linarith [norm_sub_le_norm_sub_add_norm_sub (y+p.shift v) x ν.1])
  apply out.2
  refine ⟨out.1,?_⟩
  rw [eq]
  refine inside_move (by have := c.Rpos; omega) hi fun w hw => ?_
  rw [norm_sub_rev x]
  exact lt_trans (add_lt_add_right bad _) (c.edge_room low _ hw)

lemma far_last (he : e ∈ (run a U).seams j p ν)
    (hx : ‖x-centre (a.R j) p ν‖ ≤ 9*length (run a U) j)
    (low : coord a j p ν x ≤ 4.51*length (run a U) j)
    (mem : e.periodic = false → p.wrap x ∈ polygon a j p ν) :
    let b := seamPeriod p q e
    ∀ y ∈ (pieces (run a U) j p q ν e).F, width a j ≤ sepDist b y.1 (b.wrap x) := by
  intro b y hy
  rcases Finset.mem_union.mp hy with g|g
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp g
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    change w ∈ beyond (a.R j) e.periodic at hw
    obtain ⟨sq,t,hw⟩ := band_mem.mp hw
    have mem : w ∈ supplied (a.R j) e.oldCore e.periodic :=
      Finset.mem_filter.mpr ⟨sq,Or.inr (by omega),Or.inl t⟩
    apply away_wrap
    apply c.far_shift e hx (seam_range c.toBandSize c.cold he mem)
    have le := c.low he mem (by exact_mod_cast hw : (5:ℝ)*a.R j ≤ rad w)
    exact le_trans (by linarith [c.lp,c.bounds.2]) le
  split at g
  · contradiction
  next off =>
    have t := Bool.eq_false_iff.mpr off
    rw [show b = p by simp [b,seamPeriod,t]]
    exact c.far_fixed hx low (mem t) ((prescribed he t).2.2.2 _ g)

end Context
end Orient.Swap.End
