import Order.PowerInterpolation

noncomputable section
open LJ Set
namespace Orient.Vib.Mod
open Concrete FinVol

def piecePower {M : ℕ} (g : ℝ → ℝ) (s : ℝ) (F : Field M → ℝ) (y : ℝ × Field M) :=
  g y.1 * F ((s/y.1) • y.2)

theorem joint_pair (w : Window) :
    ∃ x ∈ interval w, ∃ y ∈ interval w, ∃ g h : ℝ → ℝ,
      ContDiffOn ℝ 2 g (Ioi 0) ∧ ContDiffOn ℝ 2 h (Ioi 0) ∧
      ∀ (a : Params), a.w = w → ∀ (M : ℕ) (R : ℝ) (z : ℝ × Field M), 0 < z.1 →
        pairs a z.1 R z.2 = piecePower g x (pairs a x R) z + piecePower h y (pairs a y R) z := by
  obtain ⟨x,hx,y,hy,g,h,p,q,e⟩ := power_interpolation w
  refine ⟨x,hx,y,hy,g,h,p,q,?_⟩
  rintro a rfl M R ⟨t,u⟩ ht
  have d := e _ (pairs_powers a R (t⁻¹ • u)) t ht
  change 0 < t at ht
  simpa only [smul_smul,mul_inv_cancel₀ ht.ne',one_smul,piecePower,div_eq_mul_inv] using d

lemma piecePower_regular {M : ℕ} {g : ℝ → ℝ} {s : ℝ} {F : Field M → ℝ}
    (p : ContDiffOn ℝ 2 g (Ioi 0)) (q : ContDiff ℝ 2 F) (z : ℝ × Field M) (h : 0 < z.1) :
    ContDiffAt ℝ 2 (piecePower g s F) z :=
  ((p.contDiffAt (isOpen_Ioi.mem_nhds h)).comp z contDiffAt_fst).mul
    (q.contDiffAt.comp z ((contDiffAt_const.div contDiffAt_fst h.ne').smul contDiffAt_snd))

end Orient.Vib.Mod
