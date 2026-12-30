import Order.SmallLists

noncomputable section
open LJ hiding phi
open Finset Real Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

lemma shield_rescale (a : Params) (V : Finset Lattice) {x l : ℝ}
    (hx : 0 < x) (hl : 0 < l) (q : Patch) :
    shield a V (triPoint l) q = shield a V (triPoint x) ((x/l) • q) := by
  let c := x/l
  have hc : 0 < c := div_pos hx hl
  have tr (v : Lattice) : triPoint x v = c • triPoint l v := by
    unfold c
    rw [Local.triPoint_smul l,smul_smul,div_mul_cancel₀ _ hl.ne',Local.triPoint_smul x]
  have scale (r t : ℝ) : cap (c*r) (c*t) = cap r t := by
    unfold cap fall
    rw [mul_left_comm 2 c,← mul_sub,← mul_sub,mul_div_mul_left _ _ hc.ne']
  change _ = shield a V (triPoint x) (c • q)
  unfold shield
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [triPoint_sub,triPoint_sub,tr,Pi.smul_apply,Pi.smul_apply,← smul_sub,
    norm_smul,norm_smul,Real.norm_of_nonneg hc.le,mul_left_comm (a.pairTol*√a.β) c,scale]

theorem joint_shield {a : Params} {U : Correction} {L x : ℝ}
    (m : Margin a x) (reg : Regular a.η L U) {M : ℕ}
    (k : ℕ) (i : Sites M) (u : Field M) :
    ContDiffAt ℝ 2 (fun y : ℝ × Field M => shielded a U y.1 k (relative i y.2)) (x,u) := by
  let V := offsets (listRadius a*2^k)
  let q := fun y : ℝ × Field M => (x/y.1) • relative i y.2
  let z := fun y : ℝ × Field M => triPoint y.1 + (√a.β)⁻¹ • relative i y.2
  have hx : 0 < x := by linarith [m.eta,m.gap]
  have rel (j : Lattice) :
      ContDiffAt ℝ 6 (fun y : ℝ × Field M => relative i y.2 j) (x,u) :=
    (relative_smooth i j).contDiffAt.comp (x,u) contDiffAt_snd
  have scale : ContDiffAt ℝ 6 (fun y : ℝ × Field M => x/y.1) (x,u) :=
    contDiffAt_const.div contDiffAt_fst hx.ne'
  have hq (j : Lattice) : ContDiffAt ℝ 6 (fun y => q y j) (x,u) := scale.smul (rel j)
  -- Keep the shield at spacing x, absorbing the variable spacing into q.
  have eq : (fun y : ℝ × Field M => shielded a U y.1 k (relative i y.2)) =ᶠ[𝓝 (x,u)]
      (fun y => shield a V (triPoint x) (q y) * phi U V k (z y)) := by
    have pos : ∀ᶠ y : ℝ × Field M in 𝓝 (x,u), 0 < y.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hx)
    exact pos.mono fun y hy => congrArg (· * phi U V k (z y))
      (shield_rescale a V hx hy (relative i y.2))
  refine ContDiffAt.congr_of_eventuallyEq ?_ eq
  by_cases sep : Apart a.η (z (x,u)) (insert 0 V)
  · have zero (y) : z y 0 = 0 := by simp [z,triPoint_zero,relative,at_zero]
    have hv : 0 ∉ V := by simp [V,offsets_iff]
    have smooth (j : Lattice) : ContDiffAt ℝ 6 (fun y => z y j) (x,u) := by
      have tri : ContDiffAt ℝ 6 (fun y : ℝ × Field M => triPoint y.1 j) (x,u) := by
        rw [show (fun y : ℝ × Field M => triPoint y.1 j) = (fun y => y.1 • triPoint 1 j)
          from funext fun y => Local.triPoint_smul _ _]
        exact contDiffAt_fst.smul contDiffAt_const
      exact tri.add (contDiffAt_const.smul (rel j))
    exact ((shield_smooth m V (q := q) hq).mul
      (phi_smooth reg m.eta.le zero hv sep smooth k)).of_le (by norm_num)
  have off := shield_off m V (x := (x,u)) (q := q) (fun j => (hq j).continuousAt)
    (by simpa only [q,z,div_self hx.ne',one_smul] using sep)
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (off.mono fun _ h => mul_eq_zero_of_left h _)

end Orient.Vib.Mod
