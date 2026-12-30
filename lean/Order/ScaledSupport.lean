import Order.ShieldRegular
import Order.RayLine

noncomputable section
open LJ Real Finset Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

lemma moving_shield {a : Params} {x : ℝ} (hx : 0 < x) (V : Finset Lattice)
    (q v : Patch) (h : ℝ) :
    (fun t : ℝ => shield a V (triPoint (x+t*h)) (q+t • v)) =ᶠ[𝓝 0]
      (fun t => shield a V (triPoint x) (q + clock (h/x) t • (v-(h/x) • q))) := by
  have pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < x+t*h :=
    (show ContinuousAt (fun t => x+t*h) (0:ℝ) by fun_prop).eventually
      (lt_mem_nhds (by simpa))
  filter_upwards [pos,rescaled_ray q v hx x h] with t p e
  rw [shield_rescale a V hx p,e,div_self hx.ne',one_smul,one_smul]

lemma moving_bound {a : Params} {x : ℝ} (m : Margin a x) (hβ : 1 ≤ a.β) (k : ℕ)
    (q v : Patch) (h D B : ℝ) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (control : ∀ i ∈ insert 0 (offsets (B*2^k)), ‖q i‖ ≤ 2*a.pairTol*√a.β*x*(B*2^k))
    (speed : ∀ i ∈ insert 0 (offsets (B*2^k)), ‖v i‖ ≤ D) :
    let Z := (1+B)*2^k*|h|+D
    (∀ i ∈ insert 0 (offsets (B*2^k)), ‖(v-(h/x) • q) i‖ ≤ √a.β*Z) ∧
    (∀ i ∈ offsets (B*2^k), ‖(h • triPoint 1 + (√a.β)⁻¹ • v) i‖ ≤ Z) := by
  intro Z
  have hp : 0 < x := by linarith [m.eta,m.gap]
  have bs := Real.one_le_sqrt.mpr hβ
  have bp := zero_lt_one.trans_le bs
  constructor
  · intro i hi
    rw [Pi.sub_apply,Pi.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hp]
    refine (add_le_add (speed i hi) (mul_le_mul_of_nonneg_left (control i hi) (by positivity))).trans ?_
    rw [show |h|/x*(2*a.pairTol*√a.β*x*(B*2^k)) =
      2*a.pairTol*(√a.β*B*2^k*|h|) by field_simp]
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right (show 2*a.pairTol ≤ 1 by linarith [m.small])
      (show 0 ≤ √a.β*B*2^k*|h| by positivity),le_mul_of_one_le_left hd bs,
      show 0 ≤ √a.β*2^k*|h| by positivity]
  intro i hi
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg (by positivity)]
  have p := mul_le_mul_of_nonneg_left ((offsets_iff _ _).mp hi).2 (abs_nonneg h)
  have t := (mul_le_of_le_one_left (norm_nonneg (v i)) (inv_le_one_of_one_le₀ bs)).trans
    (speed i (mem_insert_of_mem hi))
  unfold Z
  linarith only [p,t,show 0 ≤ 2^k*|h| by positivity]

end Orient.Vib.Mod
