import Orient.Evo.Assembly
import Orient.Design.Timing

open Filter Set
namespace Orient.Evo
open Concrete

lemma minL_le (w : Window) : ∀ᶠ a in table w, ∀ j, a.minL j ≤ a.radius j := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L hL Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 11 < 26) 1,
    knobs_large (by decide : 14 < 26) 1] with h hl hb
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (1:ℝ)] with β hβ hβ'
  intro t _
  let a := sample w q η L Ct ct h β t
  have l : 1 ≤ a.Lstar := hl.le
  have b : 0 < a.B := Nat.ceil_pos.mpr (zero_lt_one.trans hb)
  rintro (_|j)
  · change L ≤ a.Lstar * (a.R 0:ℝ)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) l)
    rw [Params.R,pow_zero,mul_one]
    exact (show L ≤ β^2 by nlinarith).trans (Nat.le_ceil (β^2))
  · change a.Lstar * (a.R j : ℝ) ≤ a.Lstar * (a.R (j+1) : ℝ)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right b (Nat.le_succ j)))) (zero_le_one.trans l)

theorem propagation_of_finite (finite : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j → r.Four j → r.Inflow j →
      (∃ V, solves r j V) ∧ ∀ t ∈ Icc (0:ℝ) 1, FiniteBounds r j (r.flow j t)) :
    Propagation D := by
  intro w
  filter_upwards [minL_le w,finite w] with a l f
  intro ha v c U hu j i s g four hi
  obtain ⟨ex,b⟩ := f ha v c U hu j i s g four hi
  exact propagated v c ha hu i (l j) hi ex b

end Orient.Evo
