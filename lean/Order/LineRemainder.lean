import Order.SiteDeriv

noncomputable section
open Real Set
namespace Orient.Vib.Mod

theorem line_remainder {F : ℝ → ℝ} {B : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ d e, Line (fun s => F (t+s)) d e ∧ |e| ≤ B) :
    |F 1 - F 0 - deriv F 0| ≤ B := by
  have jets (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (deriv F t) t ∧ HasDerivAt (deriv F) (deriv (deriv F) t) t ∧
        |deriv (deriv F) t| ≤ B := by
    obtain ⟨d, e, line, bound⟩ := h t ht
    obtain ⟨first, second⟩ := unshift_line (f := F) (x := t) line
    exact ⟨first.differentiableAt.hasDerivAt, second.differentiableAt.hasDerivAt,
      by rwa [second.deriv]⟩
  obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope F (deriv F) zero_lt_one
    (fun x hx => (jets x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (jets x (Ioo_subset_Icc_self hx)).1)
  rw [sub_zero, div_one] at slope
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans ht.2.le⟩
  obtain ⟨s, hs, change⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F)) ht.1
    (fun x hx => (jets x (sub hx)).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (jets x (sub (Ioo_subset_Icc_self hx))).2.1)
  rw [sub_zero] at change
  rw [← slope, ← (eq_div_iff ht.1.ne').mp change, abs_mul, abs_of_pos ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2.le).trans
    (jets s (sub (Ioo_subset_Icc_self hs))).2.2

end Orient.Vib.Mod
