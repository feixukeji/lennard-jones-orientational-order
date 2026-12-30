import Orient.PerLim

open LJ LJ.Local MeasureTheory
namespace Orient.Period
open LJ.Exp PerLim

theorem gas_count_lp {m n β μ : ℝ} (p : Period)
    (hp : 8 < p.L) (hn : 2 < n) (hm : n < m) (hb : 0 < β) :
    MemLp (N 0) 2 (p.gas m n β μ) := by
  have hp' : 4 < p.L := by linarith
  have hw : p.SmallWindow (Exp.box 0) := p.small_square _ (by simpa using hp')
  have htail : Tails n (fun _ => p.gas m n β μ) := tails_of_refill (μ := μ) hn hm hb
    (fun _ => p.gas_prob hp' hn hm hb μ)
    (fun _ => p.gas_tf hp' hn m β μ)
    (fun _ r => p.gas_refill hp' hn hm β μ (isBounded_square _ _)
      (measurableSet_cell r) (p.cell_small hp' r) hw)
  obtain ⟨C, _, hc⟩ := htail.exp 1 zero_le_one
  rw [memLp_two_iff_integrable_sq_norm N_meas.aestronglyMeasurable]
  refine ⟨(N_meas.norm.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (le_trans (lintegral_mono_ae ?_) (hc 0 0)) ENNReal.ofReal_lt_top
  filter_upwards [htail.tf 0 0] with S hS
  have hle := ENNReal.toReal_mono hS (cnt_le_Tf n S 0)
  rw [N_eq, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (sq_nonneg _),
    one_mul]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

end Orient.Period
