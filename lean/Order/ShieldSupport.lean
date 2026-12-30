import Order.ShieldRegular
import Order.RayLine

noncomputable section
open LJ Real Finset Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

theorem shield_support {a : Params} {x B : ℝ} (m : Margin a x) (hb : 0 ≤ B)
    (k : ℕ) (q v : Patch) (hq : q 0 = 0) (h : ℝ) :
    let V := offsets (B*2^k)
    let f := fun t : ℝ => shield a V (triPoint (x+t*h)) (q+t • v)
    (f =ᶠ[𝓝 0] fun _ => 0) ∨
      (Apart a.η (triPoint x + (√a.β)⁻¹ • q) (insert 0 V) ∧
        ∀ i ∈ insert 0 V, ‖q i‖ ≤ 2*a.pairTol*√a.β*x*(B*2^k)) := by
  intro V f
  have hx : 0 < x := by linarith [m.eta,m.gap]
  let w := fun t : ℝ => (x/(x+t*h)) • (q+t • v)
  have w0 : w 0 = q := by simp [w,div_self hx.ne']
  have line : ContinuousAt (fun t : ℝ => x+t*h) 0 := by fun_prop
  have pos : 0 < x+(0:ℝ)*h := by simpa using hx
  have eq : f =ᶠ[𝓝 0] fun t => shield a V (triPoint x) (w t) :=
    (line.eventually (lt_mem_nhds pos)).mono fun t ht => shield_rescale a V hx ht _
  have cont (i : Lattice) : ContinuousAt (fun t => w t i) 0 := by
    simp only [w,Pi.smul_apply,Pi.add_apply]
    exact (continuousAt_const.div line pos.ne').smul (by fun_prop)
  by_cases off : f =ᶠ[𝓝 0] fun _ => 0
  · exact .inl off
  right
  constructor
  · by_contra fail
    exact off (eq.trans (shield_off m V cont (by rwa [w0])))
  intro i hi
  have hp := mul_pos m.tol (sqrt_pos.mpr m.beta)
  by_cases iz : i = 0
  · rw [iz,hq,norm_zero]
    have := m.tol
    positivity
  have vi : i ∈ V := (mem_insert.mp hi).resolve_left iz
  have radius : ‖triPoint x i - triPoint x 0‖ ≤ x*(B*2^k) := by
    rw [triPoint_zero,sub_zero,Local.triPoint_smul x,norm_smul,Real.norm_of_nonneg hx.le]
    exact mul_le_mul_of_nonneg_left ((offsets_iff _ _).mp vi).2 hx.le
  by_contra! large
  -- Even if the root moves, the pair (i,0) stays beyond the cutoff near zero.
  have gap : 2*(a.pairTol*√a.β*‖triPoint x i-triPoint x 0‖) < ‖w 0 i-w 0 0‖ := by
    rw [w0,hq,sub_zero]
    linarith only [large,mul_le_mul_of_nonneg_left radius hp.le]
  have rpos := mul_pos hp (m.eta.trans (m.apart _ i hi 0 (mem_insert_self _ _) iz))
  apply off
  refine eq.trans ?_
  filter_upwards [((cont i).sub (cont 0)).norm.eventually (lt_mem_nhds gap)] with t ht
  rw [shield,← Real.sqrt_zero]
  congr 1
  apply prod_eq_zero hi
  apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm iz,mem_insert_self _ _⟩)
  exact fall_zero (by linarith only [rpos]) ht.le

end Orient.Vib.Mod
