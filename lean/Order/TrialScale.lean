import Order.ExitTuning
import Order.PositionCap

noncomputable section
open LJ Real Filter
namespace Orient.Rec

theorem trial_scale (w : Window) (K : ℝ) (hk : 0 < K) : ∀ᶠ a in table w,
    130*K ≤ a.C₁ ∧
    ∀ t ∈ Set.Icc a.tlo a.thi, ∀ i,
      K*a.lam ≤ discRadius a i/2 ∧
      4*(K*a.lam)/(a.R i:ℝ) ≤ Exp.ell a.w.m a.w.n t/100 := by
  obtain ⟨C, hC⟩ := Concrete.interval w
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 4 < 26) (max 0 C),
    knobs_large (by decide : 13 < 26) (130*K), knobs_large (by decide : 14 < 26) 0,
    knobs_large (by decide : 18 < 26) 0] with h hc large hB hlam
  have cz : 0 < h 4 := (le_max_left _ _).trans_lt hc
  have low := (hC (h 4) ((le_max_right _ _).trans hc.le)).pos
  let M := K*(h 18)⁻¹
  have pos : 0 < M := mul_pos hk (inv_pos.mpr hlam)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (h 4*(400*M))] with β hβ big
  intro _ _
  refine ⟨large.le, fun t mem i => ?_⟩
  have lower : (h 4)⁻¹ ≤ Exp.ell w.m w.n t := by
    rw [inv_le_iff_one_le_mul₀ cz, mul_comm]
    exact low t mem
  let R := ((⌈β^2⌉₊*⌈h 14⌉₊^i : ℕ) : ℝ)
  have grow : β ≤ R :=
    (le_self_pow₀ hβ (by decide : (2:ℕ) ≠ 0)).trans ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos (Nat.ceil_pos.mpr hB) i))))
  have hR := zero_lt_one.trans_le (hβ.trans grow)
  have bound : 400*M ≤ (h 4)⁻¹*R := (le_inv_mul_iff₀ cz).mpr (big.trans grow)
  change M ≤ (h 4)⁻¹*R/4/2 ∧ 4*M/R ≤ Exp.ell w.m w.n t/100
  constructor
  · linarith only [bound, pos]
  rw [div_le_iff₀ hR]
  linarith only [bound, mul_le_mul_of_nonneg_right lower hR.le]

end Orient.Rec
