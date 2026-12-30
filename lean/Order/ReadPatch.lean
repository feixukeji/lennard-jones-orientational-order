import Order.BlockBands
import Order.BlockBox

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem level_dual {M N d : ℕ} (f : Lattice → Fin N) (U : Law d (N*2))
    (j : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ w z, ∀ v ∈ square (patchSize M),
      ‖part M (field f (evaluate U.A w)) j v‖^2 ≤ B * Mod.D₂ U.K z w w) :
    (levels M f j).Dual U (2*B) := by
  have pos : 0 < (patchSize M : ℝ) := by exact_mod_cast size_pos M
  refine ⟨fun _ => ((patchSize M : ℝ)⁻¹)^2 * B, ?_, fun i => ⟨by positivity, ?_⟩⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (levels M f j).n = (square (patchSize M)).card * 2 from rfl, square_card]
    push_cast
    apply le_of_eq
    field_simp
  · intro z w
    let S := square (patchSize M)
    let y : Fin S.card × Fin 2 := finProdFinEquiv.symm i
    let v := point S y.1
    rw [← evaluate_apply]
    change (evaluate U.A w ((patchSize M : ℝ)⁻¹ • direction M f j v y.2))^2 ≤ _
    rw [map_smul, smul_eq_mul, read_direction, mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have coord := PiLp.norm_apply_le (part M (field f (evaluate U.A w)) j v) y.2
    have sq := pow_le_pow_left₀ (norm_nonneg _) coord 2
    rw [Real.norm_eq_abs, sq_abs] at sq
    exact sq.trans (bound w z v (point_mem S y.1))

theorem resolution_identity {N : ℕ} (M : ℕ) (f : Lattice → Fin N) :
    Mod.Resolves (chartSite (square (patchSize M)) f) (levels M f) (rootLevel M+1) := by
  intro w
  let L : Read N := (innerSL ℝ w).toLinearMap
  have read (v : Vec (N*2)) : ⟪v, w⟫ = L v := real_inner_comm w v
  simp_rw [read, level_mass M f L]
  unfold chartSite
  rw [← sum_div, parseval, field_mass, square_card, Nat.cast_pow]

end Orient.Vib.Block
