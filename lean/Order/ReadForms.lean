import Order.GraphFormPatch

/-! Localized mass and gradient on the same set of coordinates. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Cpl FinVol

variable {N d M a : ℕ} {t c : ℝ}

lemma bounds_of_read (D : Finset Lattice) (f : Lattice → Fin N)
    (U : Law d (N*2)) (ht : 0 < t) (hc : 0 < c)
    (Z : Vec d → ℝ)
    (form : ∀ z w, c*Z w+2*t*‖w‖^2 ≤ Mod.D₂ U.K z w w)
    (patch : ∀ w, let X := field f (evaluate U.A w)
      Swap.Str.mass₂ D X ≤ ‖w‖^2 ∧ Swap.Str.gradient D X ≤ 12*Z w) (z w) :
    let X := field f (evaluate U.A w)
    c/12*Swap.Str.gradient D X + 2*t*Swap.Str.mass₂ D X ≤ Mod.D₂ U.K z w w := by
  intro X
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (patch w).2
    (by positivity : 0 ≤ c/12)) (mul_le_mul_of_nonneg_left (patch w).1 (by positivity))) ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (12:ℝ) ≠ 0)]
  exact form z w

lemma expand_fit (hm : 16 ≤ M) (half : 2*a ≤ patchSize M) :
    enlarged (patchSize M) a ⊆ ball M := by
  intro v hv
  have h := (scale_bounds hm).1
  simp only [enlarged,mem_product,mem_Ico] at hv
  apply Rec.Fibre.in_ball.mpr
  unfold hex rad
  omega

lemma bigger (n a : ℕ) : square n ⊆ enlarged n a := by
  intro v hv
  simp only [enlarged,square,mem_product,mem_Ico] at hv ⊢
  omega

lemma weights_ok {ζ : Lattice → ℝ}
    (half : 2*a ≤ patchSize M) (one : ∀ v ∈ square (patchSize M), ζ v = 1) :
    let D := enlarged (patchSize M) a
    0 < weightSum D ζ ∧ D.card ≤ 4*weightSum D ζ := by
  intro D
  have p := weight_floor (bigger (patchSize M) a) one
  refine ⟨lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr (patch_nonempty M))) p,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 4))
  unfold D
  rw [enlarged_card,square_card]
  have h : patchSize M+2*a ≤ 2*patchSize M := by omega
  exact_mod_cast (Nat.pow_le_pow_left h 2).trans_eq (by ring)

end Orient.Vib.Block
