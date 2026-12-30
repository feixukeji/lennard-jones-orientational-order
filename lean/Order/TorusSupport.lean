import Order.ListMoments

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib

variable {M : ℕ} {w : Field M → ℝ} {s : ℝ}

lemma Weight.supports (hw : Weight w) (hs : 0 < s) :
    SupportsTrace (freeLog w) (trace w) s := by
  intro x hx y hy
  have px := hs.trans_le hx
  have py := hs.trans_le hy
  have pos := hw.pos px
  let I := ∫ u : Field M, squares u * weighted w x u
  let A := (x-y)*(I/partition w x)
  have support (u : Field M) :
      exp A * ((1-A)*weighted w x u + (x-y)*(squares u*weighted w x u)) ≤
        weighted w y u := by
    calc
      _ = exp A * (((x-y)*squares u-A+1)*weighted w x u) := by ring
      _ ≤ exp A * (exp ((x-y)*squares u-A)*weighted w x u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hw.nn x u)) (exp_pos _).le
      _ = _ := by
        rw [← mul_assoc,← exp_add,weighted,weighted,mul_left_comm,← exp_add,
          show A+((x-y)*squares u-A) + -x*squares u = -y*squares u by ring]
  have bound : exp A * partition w x ≤ partition w y := by
    have a := (hw.integrable px).const_mul (1-A)
    have b := (FinVol.weighted_sq_int hw px).const_mul (x-y)
    have h := integral_mono ((a.add b).const_mul (exp A)) (hw.integrable py) support
    simp only [Pi.add_apply] at h
    rw [integral_const_mul,integral_add a b,integral_const_mul,integral_const_mul] at h
    change exp A * ((1-A)*partition w x + (x-y)*I) ≤ partition w y at h
    have cancel : A * partition w x = (x-y)*I := by
      unfold A
      rw [mul_assoc,div_mul_cancel₀ _ pos.ne']
    rwa [← cancel,← add_mul,sub_add_cancel,one_mul] at h
  have logs := log_le_log (mul_pos (exp_pos _) pos) bound
  rw [log_mul (exp_pos _).ne' pos.ne',log_exp] at logs
  have le : log (partition w x) - log (partition w y) ≤ (y-x)*(I/partition w x) := by
    unfold A at logs
    linarith only [logs]
  rw [freeLog,freeLog,trace,← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right le (sq_nonneg _)

end Orient.Vib
