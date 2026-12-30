import Order.ShortRoute
import Order.AnnulusHessian

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def ringClose (a : Params) (l : ℝ) (S : Finset Lattice) (X : S → Plane) :=
  ∀ i j : S, ‖X j-X i‖ ≤ a.pairTol * √a.β * ‖triPoint l (j.val-i.val)‖

theorem ring_close {a : Params} {l H : ℝ} {R : ℕ} (m : Vib.Margin a l)
    (large : 10*H ≤ a.pairTol * √a.β * l * R)
    (X : Ring R → Plane) (size' : ∀ i, ‖X i‖ ≤ H)
    (step : ∀ i j : Ring R, hex (j.val-i.val) = 1 →
      ‖X j-X i‖ ≤ a.pairTol * √a.β * l / 10) :
    ringClose a l (Ring R) X := by
  have hl : 0 < l := by linarith only [m.gap, m.eta]
  have tol := mul_pos m.tol (Real.sqrt_pos.mpr m.beta)
  let u := extendByZero (Ring R) X
  have read (v : Ring R) : u v.val = X v := congrFun (restrict_extend _ X) v
  have edge (v) (hv : v ∈ Ring R) (w) (hw : w ∈ Ring R) (e : hex (w-v) = 1) :
      ‖u w-u v‖ ≤ a.pairTol * √a.β * l / 10 := by
    rw [read ⟨w,hw⟩, read ⟨v,hv⟩]
    exact step _ _ e
  intro i j
  have metric (v : Lattice) : l * rad v / 5 ≤ ‖triPoint l v‖ := by
    have d : (rad v:ℝ) ≤ hex v := Nat.cast_le.mpr (le_max_left _ _)
    linarith only [hex_lower hl v, mul_le_mul_of_nonneg_left d hl.le, norm_nonneg (triPoint l v)]
  have bound := mul_le_mul_of_nonneg_left (metric (j.val-i.val)) tol.le
  by_cases close : rad (j.val-i.val) ≤ R
  · have route := short_route (by positivity) edge i.property j.property close
    rw [read j, read i] at route
    linarith only [route, bound]
  have dist : (R:ℝ) ≤ rad (j.val-i.val) := Nat.cast_le.mpr (le_of_not_ge close)
  refine (norm_sub_le _ _).trans ?_
  linarith only [size' i, size' j, large, bound,
    mul_le_mul_of_nonneg_left dist (mul_pos tol hl).le]

theorem ring_spatial {a : Params} {l d : ℝ} {S : Finset Lattice} {X : S → Plane}
    (m : Vib.Margin a l) (hd : 0 < d) (hd1 : d ≤ 1) (lo : 2*d ≤ l)
    (near : ringClose a l S X) :
    let z := ringPosition l (√a.β)⁻¹ S X
    Vib.Apart a.η z S ∧ Spatial (d⁻¹^6) z S := by
  intro z
  have hp := Real.sqrt_pos.mpr m.beta
  have hl : 0 < l := by linarith only [hd, lo]
  have lower (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      ‖triPoint l (j-i)‖/2 ≤ ‖z i-z j‖ := by
    let w := (√a.β)⁻¹ • (X ⟨j,hj⟩ - X ⟨i,hi⟩)
    have diff : z j-z i = triPoint l (j-i) + w := by
      simp only [z, ringPosition, Pi.add_apply, Pi.smul_apply, extendByZero, LinearMap.coe_mk,
        AddHom.coe_mk, dite_eq_left hi, dite_eq_left hj, add_sub_add_comm, ← smul_sub, triPoint_sub]
      rfl
    have small : ‖w‖ ≤ a.pairTol * ‖triPoint l (j-i)‖ := by
      unfold w
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_le_iff₀ hp, mul_left_comm, ← mul_assoc]
      exact near ⟨i,hi⟩ ⟨j,hj⟩
    have tri := norm_sub_le (triPoint l (j-i)+w) w
    rw [add_sub_cancel_right] at tri
    rw [norm_sub_rev, diff]
    linarith only [tri, small, mul_le_mul_of_nonneg_right m.small (norm_nonneg (triPoint l (j-i))),
      norm_nonneg (triPoint l (j-i))]
  constructor
  · intro i hi j hj ne
    linarith only [m.gap, Vib.Mod.tri_le (sub_ne_zero.mpr ne.symm) l, lower i hi j hj]
  intro i hi j hj
  have dist := lower i hi j hj
  rw [Vib.pt_scale, norm_smul, Real.norm_of_nonneg hl.le] at dist
  have scaled : d*(1+‖Vib.pt (j-i)‖) ≤ 1+‖z i-z j‖ := by
    linarith only [hd1, dist, mul_le_mul_of_nonneg_right lo (norm_nonneg (Vib.pt (j-i)))]
  rw [sixth, decayKernel, inv_pow, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) scaled 6)

end Orient.Swap.Str
