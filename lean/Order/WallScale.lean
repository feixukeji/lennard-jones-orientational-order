import Order.MotionTest

/-! Split the exponential decay between the wall strength and the
change of its argument. This avoids a volume error on retained tests. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {m : ℕ}

def damping (a : Params) (c t : ℝ) (i : TestIndex b m) :=
  wallPrice a (c/2) (t/2) 1 i

lemma damping_pos (a : Params) (c t : ℝ) (i : TestIndex b m) :
    0 < damping a c t i := by unfold damping wallPrice; positivity

lemma damping_le {a : Params} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hβ : 0 < a.β)
    (i : TestIndex b m) : damping a c t i ≤ 1 := by
  rw [damping,wallPrice,one_mul,exp_le_one_iff,neg_mul,neg_mul]
  exact neg_nonpos.mpr (by positivity)

lemma damping_sq (a : Params) (c t B : ℝ) (i : TestIndex b m) :
    wallPrice a c t B i = B*(damping a c t i)^2 := by
  rw [damping,wallPrice,wallPrice,one_mul,pow_two (exp _),← exp_add]
  congr 2
  ring

lemma three_terms {x y z a w : ℝ} (hw : 0 < w) :
    a*(x+y+z) ≤ (1/w)*a^2 + w*(x^2+y^2+z^2) := by
  rw [div_mul_eq_mul_div,one_mul]
  apply le_of_mul_le_mul_left _ hw
  rw [mul_add w (_/_),mul_div_cancel₀ _ hw.ne']
  linarith only [sq_nonneg (a-2*w*x),sq_nonneg (a-2*w*y),sq_nonneg (a-2*w*z),sq_nonneg a]

lemma triple_budget {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g h u : Ω → ℝ} {B K R s c w : ℝ}
    (hc : 0 < c) (hw : 0 < w) (le : w ≤ 1)
    (hf : Budget μ (fun x => f x^2) (B*w^2))
    (hg : Budget μ (fun x => g x^2) (256/c))
    (hh : Budget μ (fun x => h x^2) (4*R/c))
    (hu : Integrable u μ) (hs : s^2 ≤ K)
    (dom : ∀ x, u x ≤ f x*(g x+s+h x)) :
    Budget μ u (B+256/c + (1+4/c)*w*(K+R)) := by
  have hs' : Budget μ (fun _ => s^2) K := ⟨integrable_const _,by simpa using hs⟩
  have a := hf.mul (show 0 ≤ 1/w by positivity)
  have b := ((hg.add hs').add hh).mul hw.le
  have price : 1/w*(B*w^2) + w*(256/c+K+4*R/c) ≤ B+256/c+(1+4/c)*w*(K+R) := by
    have bn : 0 ≤ B := nonneg_of_mul_nonneg_left
      ((integral_nonneg (fun _ => sq_nonneg _)).trans hf.2) (by positivity)
    have hR := (le_div_iff₀ hc).mp ((integral_nonneg (fun _ => sq_nonneg _)).trans hh.2)
    have rn : 0 ≤ R := by linarith only [hR]
    have kn := (sq_nonneg _).trans hs
    rw [show 1/w*(B*w^2) = B*w by field_simp]
    have a := mul_le_of_le_one_right bn le
    have b := mul_le_of_le_one_left (by positivity : 0 ≤ 256/c) le
    simp only [div_eq_mul_inv] at b ⊢
    linarith only [a,b,mul_nonneg hw.le rn,show 0 ≤ 4*c⁻¹*w*K by positivity]
  exact ((a.add b).mono price).major hu fun x => (dom x).trans (three_terms hw)

end Orient.Vib.Pinned.Net
