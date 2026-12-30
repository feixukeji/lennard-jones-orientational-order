import Order.AnnulusPairs
import Orient.Evo.Low.Linear

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def barePairs (a : Params) (l : ℝ) (S : Finset Lattice) (X : S → Plane) :=
  a.β/2*(∑ i : S, ∑ j ∈ univ.erase i, Gen.V a.w.m a.w.n
    ‖triPoint l (j.val-i.val)+(√a.β)⁻¹ • (X j-X i)‖)

private lemma pair_affine_term {a : Params} {l : ℝ} {z q : Plane} (m : Vib.Margin a l)
    (hz : l ≤ ‖z‖) (small : ‖q‖ ≤ a.pairTol * √a.β * ‖z‖) :
    a.β/2*Evo.Low.V a (z+(√a.β)⁻¹ • q) = pair a z q/2 +
      a.β/2*(√a.β)⁻¹*fderiv ℝ (Evo.Low.V a) z q + a.β/2*Evo.Low.V a z := by
  have pos : 0 < ‖z‖ := by linarith only [m.eta,m.gap,hz]
  have radius := mul_pos (mul_pos m.tol (Real.sqrt_pos.mpr m.beta)) pos
  have flat : cap (a.pairTol * √a.β * ‖z‖) ‖q‖ = 1 :=
    Evo.Low.flat (by linarith only [radius]) small
  have linear : deriv (fun t : ℝ => Evo.Low.V a (z+t • q)) 0 =
      fderiv ℝ (Evo.Low.V a) z q := by
    have d : DifferentiableAt ℝ (Evo.Low.V a) z :=
      Evo.Low.potential_diff a.w (norm_pos_iff.mp pos)
    have at0 : HasFDerivAt (Evo.Low.V a) (fderiv ℝ (Evo.Low.V a) z) (z+(0:ℝ) • q) := by
      simpa only [zero_smul,add_zero] using d.hasFDerivAt
    exact (at0.comp_hasDerivAt 0 (Vib.Mod.Line.affine z q 0)).deriv
  have eq : pair a z q = a.β*(Evo.Low.V a (z+(√a.β)⁻¹ • q) - Evo.Low.V a z -
      (√a.β)⁻¹*fderiv ℝ (Evo.Low.V a) z q) := by
    rw [← linear]
    unfold pair
    dsimp only
    rw [flat,one_mul,add_sub_cancel,zero_smul,add_zero]
    rfl
  rw [eq]
  ring

theorem pair_affine {a : Params} {l : ℝ} {S : Finset Lattice} (m : Vib.Margin a l) :
    ∃ (F : (S → Plane) →ₗ[ℝ] ℝ) (c : ℝ), ∀ X : S → Plane,
      (∀ i j : S, ‖X j-X i‖ ≤ a.pairTol * √a.β * ‖triPoint l (j.val-i.val)‖) →
      barePairs a l S X = ringPairs a l S X + F X + c := by
  let z (i j : S) := triPoint l (j.val-i.val)
  let site := LinearMap.proj (R := ℝ) (φ := fun _ : S => Plane)
  let D (i j : S) := (fderiv ℝ (Evo.Low.V a) (z i j)).toLinearMap.comp (site j-site i)
  let F := (a.β/2*(√a.β)⁻¹) • ∑ i : S, ∑ j ∈ univ.erase i, D i j
  let c := a.β/2 * ∑ i : S, ∑ j ∈ univ.erase i, Evo.Low.V a (z i j)
  refine ⟨F,c,fun X small => ?_⟩
  simp only [barePairs,ringPairs,F,c,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,
    mul_sum,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have ne : j.val-i.val ≠ 0 := sub_ne_zero.mpr (fun e => (mem_erase.mp hj).1 (Subtype.ext e))
  exact pair_affine_term m (Vib.Mod.tri_le ne l) (small i j)

end Orient.Swap.Str
