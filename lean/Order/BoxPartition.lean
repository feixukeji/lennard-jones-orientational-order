import Order.PriceBounds
import Order.QuietBox
import Order.BoxVolume

/-! On the unit ball at every site, telescoping the edges makes all
dyadic contrasts small simultaneously, independently of the top bit. -/
noncomputable section
open LJ Finset Real Filter
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {a : Params} {U : Correction} {x c C : ℝ}

lemma Valid.lower_partition (p : Valid a U x c C M) (hm : 0 < M)
    (big : 1000 ≤ a.b*√a.β) (k n : ℕ) :
    -((6*C+1)*sites M) ≤ log (partition (regularBase a U k x n (M := M)) (startMass M)) := by
  obtain ⟨meas,size,fin⟩ := unit_box M
  apply unit_log_lower (p.homogeneous k n).toWeight hm meas size fin
  intro u hu
  rw [weighted,p.forms.regular_eq p.margin p.reg.choose_spec,continued,
    quiet_box big n k u hu,add_zero,← exp_add,exp_le_exp]
  have count : squares u ≤ sites M := by
    unfold squares
    refine le_trans (b := ∑ _ : Sites M, (1:ℝ)) (sum_le_sum fun i _ =>
      pow_le_one₀ (norm_nonneg _) (hu i)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,count_sites]
  have t : startMass M ≤ 1 := by
    have v : 1 ≤ (M:ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ (by positivity : 0 < 2*(M:ℝ)^2)).mpr
    linarith [one_le_pow₀ v (n := 2)]
  have cost := mul_le_of_le_one_left (show 0 ≤ squares u from sum_nonneg fun _ _ => sq_nonneg _) t
  linarith only [cost,count,mul_le_mul_of_nonneg_left count p.forms.hi.le,(p.quadratic u).2]

lemma warm_box (w : Window) : ∀ᶠ a in table w, 1000 ≤ a.b*√a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 9 < 26) 0] with h hp
  filter_upwards [eventually_ge_atTop ((h 9*1000)^2)] with β hb
  intro x _
  exact (le_inv_mul_iff₀ hp).mpr (le_sqrt_of_sq_le hb)

end Orient.Vib.Mod
