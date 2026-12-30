import Order.TrueCorrection
import Order.TruncatedRow

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

def tailPrice (w : Window) (η : ℝ) :=
  16/baseLength w * (8*16/η+5)^2 * Swap.pairConst w η * (32/η^2)

lemma tail_price {w : Window} {t η β : ℝ} {p : Period} {b : Record} {y : b.Space}
    (he : 0 < η) (ht : η ≤ t) (one : 1 ≤ t) (_bp : 0 < β)
    (width : p.L ≤ 16*t) (low : β*baseLength w ≤ p.L)
    (card : (b.placed p y).card = b.fixed+b.free)
    (sep : separated p η (b.placed p y)) :
    β*(((b.fixed:ℝ)+b.free)*Swap.pairTail w η t) ≤ tailPrice w η := by
  have d := base_pos w
  have tp := he.trans_le ht
  have pos := Swap.pairConst_pos w he
  have bound : β ≤ 16/baseLength w * t^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ d]
    nlinarith only [low,width,one]
  have shift : t/2 ≤ t-η/2 := by linarith only [ht]
  have tail : Swap.pairTail w η t ≤ Swap.pairConst w η * (2/(η^2*(t/2)^4)) := by
    unfold Swap.pairTail
    have := half_pos tp
    gcongr
  have nn : 0 ≤ Swap.pairTail w η t := by
    unfold Swap.pairTail
    positivity
  refine (mul_le_mul bound (mul_le_mul (Root.rank_count he one width sep card) tail nn
    (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  unfold tailPrice
  field_simp
  ring

lemma price_range (w : Window) (R : ℝ) :
    ∀ᶠ a in table w, a.w = w ∧ 64*R ≤ (a.buffer:ℝ) ∧ a.η ≤ 1 ∧
      tailPrice w a.η + 2*Root.rankAllowance a.η (listRadius a) ≤ a.C/6 ∧
      ∀ j, 32*R ≤ (a.M j:ℝ) ∧ a.β ≤ (a.M j:ℝ) := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_pos : (0:ℝ) < 1))] with η he
  intro L _ Ct _ ct _
  let K := tailPrice w η + 2*Root.rankAllowance η (Mod.radius w)
  filter_upwards [knobs_large (by decide : 1 < 26) (64*R),
    knobs_large (by decide : 23 < 26) (6*K),
    knobs_large (by decide : 14 < 26) 1] with f limit price base
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (32*R)] with β hb hR
  intro x _
  refine ⟨rfl,limit.le.trans (Nat.le_ceil _),(show η < 1 from he).le,?_,?_⟩
  · change K ≤ f 23/6
    linarith only [price]
  intro j
  let a := sample w q η L Ct ct f β x
  have hB : 0 < a.B := Nat.ceil_pos.mpr (zero_lt_one.trans base)
  have le : β ≤ (a.M j:ℝ) :=
    (show β ≤ β^2 by nlinarith only [hb]).trans ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ (pow_pos hB j)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)))))
  exact ⟨hR.trans le,le⟩

end Orient.Vib.Pinned
