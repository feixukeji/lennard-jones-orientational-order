import Order.PairScale

noncomputable section
open LJ Real Set
namespace Orient.Vib.Mod
open Concrete FinVol

theorem power_interpolation (w : Window) :
    ∃ x ∈ interval w, ∃ y ∈ interval w, ∃ g h : ℝ → ℝ,
      ContDiffOn ℝ 2 g (Ioi 0) ∧ ContDiffOn ℝ 2 h (Ioi 0) ∧
      ∀ f, Powers w f → ∀ t : ℝ, 0 < t → f t = g t*f x + h t*f y := by
  have hr : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have hn : 0 < w.n := by linarith [w.hn]
  have lo : 0 < Exp.ell w.m w.n (right w + 1) := Exp.ell_pos (Concrete.hn w) w.hm (by linarith)
  have gap : Exp.ell w.m w.n (right w + 1) < Exp.ell w.m w.n 1 := by
    unfold Exp.ell
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg one_pos (by linarith) (neg_neg_of_pos (by positivity)))
      (Gen.spacing_pos (Concrete.hn w) w.hm)
  obtain ⟨x,lx,xu⟩ := exists_between gap
  obtain ⟨y,xy,yu⟩ := exists_between xu
  have hx := lo.trans lx
  have hy := hx.trans xy
  let D := x^(-w.m)*y^(-w.n) - y^(-w.m)*x^(-w.n)
  have hd : 0 < D := by
    have ratio := Real.rpow_lt_rpow_of_neg hx xy
      (show -w.m - -w.n < 0 by linarith [w.hm])
    rw [Real.rpow_sub hy, Real.rpow_sub hx, div_lt_div_iff₀ (by positivity) (by positivity)] at ratio
    exact sub_pos.mpr ratio
  let g := fun t : ℝ => (t^(-w.m)*y^(-w.n) - y^(-w.m)*t^(-w.n))/D
  let h := fun t : ℝ => (x^(-w.m)*t^(-w.n) - t^(-w.m)*x^(-w.n))/D
  have smooth (s : ℝ) : ContDiffOn ℝ 2 (fun t : ℝ => t^s) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun t ht => (show 0 < t from ht).ne')
  refine ⟨x, ⟨lx,xu⟩, y, ⟨lx.trans xy,yu⟩, g, h, ?_, ?_, ?_⟩
  · exact (((smooth _).mul contDiffOn_const).sub (contDiffOn_const.mul (smooth _))).div_const _
  · exact ((contDiffOn_const.mul (smooth _)).sub ((smooth _).mul contDiffOn_const)).div_const _
  rintro f ⟨A,B,hf⟩ t ht
  rw [hf t ht, hf x hx, hf y hy]
  unfold g h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd.ne']
  unfold D
  ring

end Orient.Vib.Mod
