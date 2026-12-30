import Order.IdealRepresentation
import Order.WallColumns
import Order.SmallLists
import Orient.Vib.History
import Orient.Swap.Loc.Bounds

noncomputable section
open LJ Filter Real MeasureTheory
open scoped Classical
namespace Orient.Swap.Str
open Concrete

private lemma ideal_growth (w : Window) (K : ℝ) :
    ∀ᶠ a in table w, K ≤ a.b^2*a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 9 < 26) 0] with f hf
  filter_upwards [eventually_ge_atTop (K/((f 9)⁻¹)^2)] with β big
  exact fun _ _ => (div_le_iff₀' (by positivity : 0 < ((f 9)⁻¹)^2)).mp big

theorem ideal_scale (w : Window) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ a in table w,
      32/(a.b^2*a.β)/(curvature c/4)*2*series 1 ≤ 1/512 ∧
      ∀ U, Numeric a → a.Valid → a.Cold → ∀ j, (run a U).Input j →
        let r := run a U
        0 < a.R j ∧ 8*2^a.topBit j ≤ a.M j ∧
        Vib.Mod.Valid a (r.zeroBit j) (r.spacing j) c C (a.M j) ∧
        ∀ i : Vib.Mod.Idx (a.M j) (a.topBit j), 32*(2:ℝ)^i.2.1.val ≤ singleRate a c i := by
  obtain ⟨c, C, hc, _, forms⟩ := Vib.Mod.complete_forms w
  refine ⟨c, C, hc, ?_⟩
  let B := 32/(curvature c/4)*2*series 1
  filter_upwards [forms, Vib.FinVol.domains w, ideal_growth w (512*B),
    ideal_growth w (32*256/c)] with a form dom large rate
  constructor
  · have pos : 0 < a.b^2*a.β := lt_of_lt_of_le (by positivity) rate
    rw [show 32/(a.b^2*a.β)/(curvature c/4)*2*series 1 = B/(a.b^2*a.β) by
      unfold B; ring, div_le_iff₀ pos]
    linarith only [large]
  intro U num valid cold j input r
  have hr : 0 < a.R j := Nat.cast_pos (α := ℝ) |>.mp (cold.1.trans_le (radius_ge num j))
  have bits : 2^a.topBit j ≤ a.R j :=
    (bit_count (by exact_mod_cast (show 1 ≤ a.R j from hr) : 1 ≤ (a.R j:ℝ))).2
  refine ⟨hr, by unfold Params.M; omega, ?_, ?_⟩
  · have ref := Vib.zero_input (r := r) valid input j le_rfl
    obtain ⟨L, _, reg, _⟩ := ref.1
    have mem := dom.extend (Vib.ref_mem a U valid j)
    exact form _ L reg (Vib.reference_norm ref) _ mem _ (by unfold Params.M; omega)
  intro i
  unfold singleRate
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp rate)
    (by positivity : 0 ≤ (2:ℝ)^i.2.1.val)]

end Orient.Swap.Str
