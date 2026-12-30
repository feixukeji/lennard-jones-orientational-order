import Order.EdgeAlgebra

noncomputable section
open LJ Real Set
namespace Orient.Vib.Mod
open Concrete FinVol

private lemma interval_slope {a b : ℝ} (gap : a < b) :
    ∃ K > 0, ∀ (f : ℝ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x ∈ Ioo a b, ContDiffAt ℝ 2 f x ∧ |f x| ≤ B ∧ |deriv (deriv f) x| ≤ B) →
      ∀ x ∈ Ioo a b, |deriv f x| ≤ K*B := by
  obtain ⟨p,ap,pb⟩ := exists_between gap
  obtain ⟨q,pq,qb⟩ := exists_between pb
  have width := sub_pos.mpr gap
  have len := sub_pos.mpr pq
  refine ⟨(b-a) + 2/(q-p), by positivity, ?_⟩
  intro f B hB hf x hx
  have sub : Icc p q ⊆ Ioo a b := fun _ h => ⟨ap.trans_le h.1, h.2.trans_lt qb⟩
  obtain ⟨c,mc,eq⟩ := exists_deriv_eq_slope f pq
    (fun y hy => (hf y (sub hy)).1.continuousAt.continuousWithinAt)
    (fun y hy => ((hf y (sub (Ioo_subset_Icc_self hy))).1.differentiableAt
      (by norm_num)).differentiableWithinAt)
  have anchor : |deriv f c| ≤ 2/(q-p)*B := by
    rw [eq, abs_div, abs_of_pos len, div_mul_eq_mul_div, div_le_div_iff_of_pos_right len]
    exact (abs_sub _ _).trans (by
      rw [two_mul]
      exact add_le_add (hf q ⟨ap.trans pq,qb⟩).2.1 (hf p ⟨ap,pb⟩).2.1)
  have hc := sub (Ioo_subset_Icc_self mc)
  have diff (y) (hy : y ∈ Ioo a b) : DifferentiableAt ℝ (deriv f) y :=
    ((hf y hy).1.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have lip := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le diff
    (fun y hy => by rw [Real.norm_eq_abs]; exact (hf y hy).2.2) hc hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at lip
  have span : |x-c| ≤ b-a := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hc.1,hc.2]
  rw [add_mul, mul_comm (b-a), ← sub_add_cancel (deriv f x) (deriv f c)]
  exact (abs_add_le _ _).trans (add_le_add (lip.trans (mul_le_mul_of_nonneg_left span hB)) anchor)

theorem slope_size (w : Window) :
    ∃ K > 0, ∀ (f : ℝ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x ∈ interval w, ContDiffAt ℝ 2 f x ∧ |f x| ≤ B ∧
        |deriv (deriv f) x| ≤ B) → ∀ x ∈ interval w, |deriv f x| ≤ K*B := by
  have hr : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have hn : 0 < w.n := by linarith [w.hn]
  unfold FinVol.interval Exp.ell
  apply interval_slope
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg one_pos (by linarith) (neg_neg_of_pos (by positivity)))
    (Gen.spacing_pos (Concrete.hn w) w.hm)

end Orient.Vib.Mod
