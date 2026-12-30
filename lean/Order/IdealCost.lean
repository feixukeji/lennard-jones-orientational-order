import Order.IdealCorrection

noncomputable section
open LJ Real Filter
namespace Orient.Evo.Low
open Concrete

private lemma seam_pair_bound {a : Params} {M : ℕ} (he : 0 < a.η) (hm : (4:ℝ) ≤ M) :
    pairRemainder a M ≤ Swap.pairConst a.w a.η * 2 * 8^4 / a.η^6 / (M:ℝ)^4 := by
  have mp : 0 < (M:ℝ) := by linarith only [hm]
  have pos := Swap.pairConst_pos a.w he
  have shift : a.η*(M:ℝ)/8 ≤ a.η*(M:ℝ)/4 - a.η/2 := by
    linarith only [mul_le_mul_of_nonneg_left hm he.le]
  unfold pairRemainder Swap.pairTail
  calc
    _ ≤ Swap.pairConst a.w a.η * (2 / (a.η^2 * (a.η*(M:ℝ)/8)^4)) := by gcongr
    _ = _ := by field_simp

private lemma seam_correction_bound {a : Params} {M : ℕ} (hm : 0 < (M:ℝ))
    (s : Scale (listRadius a) M (cut (listRadius a) M)) :
    correctionRemainder a M ≤ reserve (listRadius a) * (16*listRadius a)^4 / (M:ℝ)^2 := by
  have nn : 0 ≤ reserve (listRadius a) := by unfold reserve errConst; positivity
  have back := pow_le_pow_left₀ (Nat.cast_nonneg _) s.back 4
  rw [mul_pow] at back
  rw [correctionRemainder, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left back nn]

theorem ideal_cost (w : Window) :
    ∀ᶠ a in table w, ∀ j, seamError a (a.M j) ≤ a.margin j / 3 := by
  refine (scales w).mp ?_
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  change 0 < η at he
  intro L _ Ct _ ct _
  let R := 10 + 10 / LJ.Exp.ell w.m w.n (right w)
  let A := Swap.pairConst w η * 2 * 8^4 / η^6
  let B := reserve R * (16*R)^4
  have ha : 0 ≤ A := by
    have := Swap.pairConst_pos w he
    unfold A
    positivity
  have hb : 0 ≤ B := by unfold B reserve errConst; positivity
  filter_upwards [knobs_large (by decide : 23 < 26) (3*(A+B))] with h cost
  filter_upwards [eventually_ge_atTop (1:ℝ)] with β hβ
  intro t _ sc j
  let a := sample w q η L Ct ct h β t
  let M : ℝ := a.M j
  have s : Scale R (a.M j) (cut R (a.M j)) := sc j
  have hm : 4 ≤ M := by
    have r : 4 ≤ 8*R := by linarith only [s.one]
    exact (r.trans (le_mul_of_one_le_right (by linarith only [r])
      (one_le_pow₀ (by norm_num)))).trans s.fit
  have mp : 0 < M := by linarith only [hm]
  have size : M = 100*(a.R j:ℝ) := by simp [M, Params.M]
  have rp : 0 < (a.R j:ℝ) := by linarith only [size, mp]
  have bp := zero_lt_one.trans_le hβ
  have pair : pairRemainder a (a.M j) ≤ A/M^4 := seam_pair_bound he hm
  have corr : correctionRemainder a (a.M j) ≤ B/M^2 := seam_correction_bound mp s
  change β*M^2*pairRemainder a (a.M j) + correctionRemainder a (a.M j) ≤
    h 23*β/(a.R j:ℝ)^2/3
  calc
    _ ≤ β*M^2*(A/M^4) + B/M^2 :=
      add_le_add (mul_le_mul_of_nonneg_left pair (by positivity)) corr
    _ = (β*A+B)/M^2 := by field_simp
    _ ≤ (β*A+B)/(a.R j:ℝ)^2 := by gcongr; linarith only [size, rp]
    _ ≤ (h 23*β/3)/(a.R j:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right cost.le bp.le, le_mul_of_one_le_left hb hβ]
    _ = _ := div_right_comm ..

end Orient.Evo.Low
