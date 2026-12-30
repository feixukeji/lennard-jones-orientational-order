import Order.WallScore

/-! Package a scalar bound on the squared directional derivative
in the finite-dimensional force estimates of Appendix C. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib
open Cpl

variable {d : ℕ} {K f g : Vec d → ℝ} {P : Measure (Vec d)} {B : ℝ}

theorem test_of_gradient (hk : SmoothEnergy K) (s : ContDiff ℝ 1 f) (hf : MemLp f 2 P)
    (hn : ∀ x, 0 ≤ g x) (fee : Budget P g B)
    (est : ∀ x v, (fderiv ℝ f x v)^2 ≤ g x * Mod.D₂ K x v v) :
    ∃ T : ForceTest K P f, T.expense ≤ B := by
  obtain ⟨_,_,ha,h⟩ := hk.2
  have pos (x v) : 0 ≤ Mod.D₂ K x v v := (mul_nonneg ha.le (sq_nonneg _)).trans (h x v).1
  let T : ForceTest K P f :=
    { size := 1
      coeff := fun _ x => √(g x)
      test := fun _ x v => √(Mod.D₂ K x v v)
      smooth := s
      square := hf
      moment := fun _ => by simp only [fun x => sq_sqrt (hn x)]; exact fee.1
      deriv := by
        intro x v
        rw [sum_const,card_univ,Fintype.card_fin,one_smul,← sqrt_mul (hn x)]
        exact le_sqrt_of_sq_le (by rw [sq_abs]; exact est x v)
      dual := by
        intro x v
        rw [sum_const,card_univ,Fintype.card_fin,one_smul,sq_sqrt (pos x v)] }
  refine ⟨T,?_⟩
  simp only [ForceTest.expense,T,fun x => sq_sqrt (hn x),sum_const,card_univ,Fintype.card_fin,
    one_smul]
  exact fee.2

end Orient.Vib
