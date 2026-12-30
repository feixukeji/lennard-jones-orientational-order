import Order.FarForce

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

theorem short_index {a : Params} {r : ℝ} (hb : 1 ≤ listRadius a) {M : ℕ}
    (hm : 8*listRadius a*r ≤ M) :
    ∀ k, k ∈ shortLevels a M r ↔ (2:ℝ)^k < r := by
  intro k
  rw [shortLevels, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have scale : 1 ≤ 8 * listRadius a := by linarith only [hb]
  have fit := (mul_le_mul_of_nonneg_left h.le (zero_le_one.trans scale)).trans hm
  have size : (2 : ℝ)^k ≤ M := (le_mul_of_one_le_left (by positivity) scale).trans fit
  have depth : k ≤ Nat.log 2 M :=
    Nat.le_log_of_pow_le (by decide) (by exact_mod_cast size)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le depth), fit⟩

theorem same_levels {a : Params} {r : ℝ} (hb : 1 ≤ listRadius a) {M L : ℕ}
    (hm : 8*listRadius a*r ≤ M) (hl : M ≤ L) :
    shortLevels a L r = shortLevels a M r := by
  ext k
  rw [short_index hb (hm.trans (Nat.cast_le.mpr hl)), short_index hb hm]

end Orient.Vib.Mod
