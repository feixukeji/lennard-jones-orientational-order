import Order.PixelBasis

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete Pinned FinVol Cpl

lemma pixel_estimate {M j d N : ℕ} {H : ℝ} (hj : j ≤ rootLevel M)
    (U : Law d (N*2)) (f : Lattice → Fin N) (hh : 0 ≤ H)
    (grad : ∀ x v, 1024*Swap.Str.gradient (square (patchSize M)) (field f (evaluate U.A v)) ≤
      H * Mod.D₂ U.K x v v)
    (mass : ∀ x v, ∀ u ∈ square (patchSize M), ‖field f (evaluate U.A v) u‖^2 ≤
      H*(patchSize M:ℝ)^2 * Mod.D₂ U.K x v v) (i : Pixel) (hi : i ∈ pixels M j) :
    let g := fun z => pixelValue M j (field f (evaluate U.A z)) i
    MemLp g 2 U.P ∧ (∫ z, g z ∂U.P) = 0 ∧ (∫ z, g z^2 ∂U.P) ≤ H*pixelRate M j := by
  intro g
  let u := direction M f j (pixelSite i) i.2
  have read : g = fun z => ⟪U.A u,z⟫ := by
    funext z
    rw [← evaluate_apply]
    exact (read_direction M f (evaluate U.A z) j (pixelSite i) i.2).symm
  have inside := pixel_in hi
  have dual : U.dual (H*pixelRate M j) u := by
    intro x v
    let P := field f (evaluate U.A v)
    rw [← evaluate_apply, read_direction, ← sq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (PiLp.norm_apply_le (part M P j (pixelSite i)) i.2) 2).trans ?_
    by_cases zero : j = 0
    case neg =>
      rw [pixelRate, ite_eq_right zero, mul_one]
      exact ((part_bounds hj P inside).2 zero).trans (grad x v)
    subst j
    rw [part, proj, full (size_pos M) inside, pixelRate, ite_eq_left rfl]
    have pos : 0 < ((square (patchSize M)).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨_, inside⟩)
    apply le_of_mul_le_mul_left _ pos
    refine (Swap.Str.mean_square _ P).trans ((sum_le_sum (mass x v)).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  rw [read]
  exact ⟨Orient.Couple.coord_L2 U.smooth U.gibbs (U.A u), U.mean u,
    Law.second brascampLieb (mul_nonneg hh (pixelRate_pos M j).le) dual⟩

end Orient.Vib.Block
