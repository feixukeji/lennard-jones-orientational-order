import Order.SeparatedSmooth

noncomputable section
open LJ hiding phi
open Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

variable {a : Params} {U : Correction} {l L : ℝ} {V : Finset Lattice}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {z q : E → Patch}

omit [NormedSpace ℝ E] in
lemma joint_off (m : Margin a l) (sep : Apart l (z x) (insert 0 V))
    (hz : ∀ i, ContinuousAt (fun u => z u i) x) (hq : ∀ i, ContinuousAt (fun u => q u i) x)
    (h : ¬ Apart a.η (z x+(√a.β)⁻¹ • q x) (insert 0 V)) :
    (fun u => shield a V (z u) (q u)) =ᶠ[𝓝 x] fun _ => 0 := by
  unfold Apart at h
  push Not at h
  obtain ⟨i,hi,j,hj,ne,near⟩ := h
  simp only [Pi.add_apply, Pi.smul_apply, add_sub_add_comm, ← smul_sub] at near
  let R (u : E) := a.pairTol*√a.β*‖z u i-z u j‖
  have dist := sep i hi j hj ne
  have pos : 0 < R x := mul_pos (mul_pos m.tol (sqrt_pos.mpr m.beta))
    ((show 0 < l by linarith only [m.eta, m.gap]).trans dist)
  have outside : 2*R x < ‖q x i-q x j‖ := m.outside dist.le near
  have cont : ContinuousAt R x := continuousAt_const.mul ((hz i).sub (hz j)).norm
  have twice : ContinuousAt (fun u => 2*R u) x := continuousAt_const.mul cont
  filter_upwards [cont.eventually (lt_mem_nhds pos),
    twice.eventually_lt ((hq i).sub (hq j)).norm outside] with u hu out
  rw [shield, ← Real.sqrt_zero]
  congr 1
  apply prod_eq_zero hi
  apply prod_eq_zero (mem_erase.mpr ⟨ne.symm,hj⟩)
  exact fall_zero (show R u < 2*R u by linarith only [hu]) out.le

lemma joint_guard (m : Margin a l) (sep : Apart l (z x) (insert 0 V))
    (hz : ∀ i, ContDiffAt ℝ 6 (fun u => z u i) x)
    (hq : ∀ i, ContDiffAt ℝ 6 (fun u => q u i) x) :
    ContDiffAt ℝ 6 (fun u => shield a V (z u) (q u)) x := by
  obtain ⟨S,_,mem,factors⟩ := shield_factors V
  simp_rw [factors]
  refine contDiffAt_prod fun i hi => ?_
  obtain ⟨left,right,ne⟩ := mem i hi
  let R (u : E) := a.pairTol*√a.β*‖z u i.1-z u i.2‖
  let W (u : E) := q u i.1-q u i.2
  change ContDiffAt ℝ 6 (fun u => cap (R u) ‖W u‖) x
  have dist := (show 0 < l by linarith only [m.eta, m.gap]).trans (sep _ left _ right ne)
  have pos : 0 < R x := mul_pos (mul_pos m.tol (sqrt_pos.mpr m.beta)) dist
  have dr : ContDiffAt ℝ 6 R x :=
    contDiffAt_const.mul (((hz i.1).sub (hz i.2)).norm ℝ (norm_pos_iff.mp dist))
  have dw : ContDiffAt ℝ 6 W x := (hq i.1).sub (hq i.2)
  by_cases zero : W x = 0
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    have small : ‖W x‖ < R x := by rwa [zero, norm_zero]
    filter_upwards [dw.continuousAt.norm.eventually_lt dr.continuousAt small] with u hu
    have hp : 0 < R u := (norm_nonneg _).trans_lt hu
    exact fall_one (show R u < 2*R u by linarith only [hp]) hu.le
  have twice : ContDiffAt ℝ 6 (fun u => 2*R u) x := contDiffAt_const.mul dr
  have den : 2*R x-R x ≠ 0 := by linarith only [pos]
  unfold cap fall
  rw [step_eq]
  exact (Real.smoothTransition.contDiff (n := 6)).contDiffAt.comp x
    ((twice.sub (dw.norm ℝ zero)).div (twice.sub dr) den)

def guarded (a : Params) (U : Correction) (V : Finset Lattice) (k : ℕ) (z q : Patch) :=
  shield a V z q * phi U V k (z+(√a.β)⁻¹ • q)

lemma joint_guarded (m : Margin a l) (reg : Regular a.η L U) (nz : 0 ∉ V)
    (sep : Apart l (z x) (insert 0 V)) (z0 : ∀ u, z u 0 = 0) (q0 : ∀ u, q u 0 = 0)
    (hz : ∀ i, ContDiffAt ℝ 6 (fun u => z u i) x)
    (hq : ∀ i, ContDiffAt ℝ 6 (fun u => q u i) x) (k : ℕ) :
    ContDiffAt ℝ 6 (fun u => guarded a U V k (z u) (q u)) x := by
  let Z (u : E) := z u + (√a.β)⁻¹ • q u
  by_cases apart : Apart a.η (Z x) (insert 0 V)
  · have root (u) : Z u 0 = 0 := by simp [Z, z0, q0]
    have smooth (i) : ContDiffAt ℝ 6 (fun u => Z u i) x :=
      (hz i).add (contDiffAt_const.smul (hq i))
    exact (joint_guard m sep hz hq).mul (phi_smooth reg m.eta.le root nz apart smooth k)
  have off := joint_off m sep (fun i => (hz i).continuousAt) (fun i => (hq i).continuousAt) apart
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (off.mono fun _ h => mul_eq_zero_of_left h _)

end Orient.Vib.Mod
