import Order.SelectCut
import Orient.Vib.Fin.Basic

noncomputable section
open LJ Filter Real Finset
namespace Orient.Vib.Block
open Concrete FinVol

theorem trace_table (w : Window) (B : ℝ) (N : ℕ) :
    ∀ᶠ a in table w, B ≤ a.C/4 ∧ N ≤ a.M 0 ∧
      listRadius a = Mod.radius w ∧ 1 ≤ listRadius a := by
  have radius : 1 ≤ Mod.radius w := by
    have right_pos : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge, w.he])).1
    have ell := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans right_pos)
    unfold Mod.radius
    linarith only [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 23 < 26) (4*B)] with f hf
  filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with β hβ
  intro t _
  refine ⟨?_, ?_, rfl, radius⟩
  · change B ≤ f 23 / 4
    linarith only [hf]
  · simp only [Params.M, Params.R, pow_zero, mul_one]
    change N ≤ 100 * ⌈β^2⌉₊
    have sq : (N : ℝ) ≤ β^2 := by linarith only [hβ, sq_nonneg (β - 1/2)]
    have size : N ≤ ⌈β^2⌉₊ := by exact_mod_cast sq.trans (Nat.le_ceil _)
    omega

theorem unregularize {a : Params} {U : Correction} {H B x : ℝ} {M L top : ℕ}
    (reg : Regular a.η H U) (m : Margin a x) (hm : 0 < M) (le : M ≤ L)
    (price : 2*traceCost B ≤ a.C/4)
    (charts : ∀ n t, startMass M ≤ t →
      ChartsAt (regularBase a U top x n (M := L)) (regularBase a U top x n (M := M)) t B) :
    ∀ t, startMass M ≤ t →
      |trace (base (convexEnergy a U top x L)) t - trace (base (convexEnergy a U top x M)) t| ≤
        a.C/4*(t/startMass M)^(-(5/4:ℝ)) := by
  intro t ht
  have hL := hm.trans_le le
  have low : 0 < startMass L := by unfold startMass; positivity
  have cmp : startMass L ≤ startMass M := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have pos := low.trans_le cmp
  have pt := pos.trans_le ht
  have left := (regularization m reg top L).trace_limit (base_weight m reg top L) pt
  have right := (regularization m reg top M).trace_limit (base_weight m reg top M) pt
  refine le_of_tendsto (left.sub right).abs (.of_forall fun n => ?_)
  exact ((charts n t ht).difference brascampLieb commonNoise hm ht).trans
    (mul_le_mul_of_nonneg_right price (Real.rpow_nonneg (div_nonneg pt.le pos.le) _))

end Orient.Vib.Block
