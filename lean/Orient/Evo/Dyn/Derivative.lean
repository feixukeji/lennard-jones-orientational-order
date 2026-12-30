import Orient.Evo.Dyn.Integrable

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

variable {r : Run} {j : ℕ} {p : Period} {f : Fn}

namespace Stage
variable (h : Stage r j p)
include h

lemma obs_diff (x : Sample (r.a.topBit j+1)) (t : ℝ) (ht : t ∈ unitTime) :
    HasDerivWithinAt (fun u => observable r j p f u x)
      (observable r j p f t x * (inflow r j p t (draw x) - r.exitRate j p (draw x))) unitTime t := by
  simp only [observable,ENNReal.toReal_mul]
  rw [mul_right_comm]
  exact (h.cur_diff _ _ ht).mul_const _

lemma obs_bound (x : Sample (r.a.topBit j+1)) (t : ℝ) (ht : t ∈ unitTime) :
    ‖observable r j p f t x * (inflow r j p t (draw x) - r.exitRate j p (draw x))‖ ≤
      (Real.exp (jumpBound r j p) * (jumpBound r j p + intensity r j p)) *
        observable r j p f 0 x := by
  by_cases ok : r.sectorOK j p (draw x)
  · have q := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cur_ne_top _ _ _ _ _)) (h.cur_le ht (draw x))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at q
    have d : observable r j p f t x ≤ Real.exp (jumpBound r j p)*observable r j p f 0 x := by
      simp only [observable,ENNReal.toReal_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right q ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ observable r j p f t x from ENNReal.toReal_nonneg),
      mul_right_comm (Real.exp _)]
    refine mul_le_mul d ?_ (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    have n : 0 ≤ inflow r j p t (draw x) := rate_nonneg _
    have a := h.rate t ht _ ok
    obtain ⟨b,c⟩ := h.exit (draw x)
    rw [abs_le]
    constructor <;> linarith
  simp [observable,current,ok]

lemma obs_value (t : ℝ) (x : Sample (r.a.topBit j+1)) :
    observable r j p f t x * (inflow r j p t (draw x) - r.exitRate j p (draw x)) =
      observable r j p (fun X => arriving r j p t X * f X) t x -
        observable r j p (fun X => leaving r j p X * f X) t x := by
  by_cases ok : r.sectorOK j p (draw x)
  · have n : 0 ≤ inflow r j p t (draw x) := rate_nonneg _
    simp only [observable,arriving,leaving,masked,ok,↓reduceIte,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal n,ENNReal.toReal_ofReal (h.exit _).1]
    ring
  simp [observable,current,ok]

theorem differentiate (m : Nice r j p f) {t : ℝ} (ht : t ∈ unitTime) :
    HasDerivWithinAt (fun u => (instant r j p f u).toReal)
      ((instant r j p (fun X => arriving r j p t X * f X) t).toReal -
        (instant r j p (fun X => leaving r j p X * f X) t).toReal) unitTime t := by
  let μ := refMeasure (r.a.topBit j+1) p.domain
  have z := (h.obs_integral m (left_mem_Icc.mpr zero_le_one)).1
  have a := h.obs_integral ((h.arrive_nice ht).mul m) ht
  have b := h.obs_integral (h.leave_nice.mul m) ht
  have d := integral_derivative (μ := μ)
    (f := observable r j p f) (h.obs_diff (f := f)) (h.obs_bound (f := f))
    (z.const_mul _) (fun u hu => (h.obs_integral m hu).1) ht
  simp only [μ,h.obs_value,integral_sub a.1 b.1,a.2,b.2] at d
  exact d.congr (fun u hu => (h.obs_integral m hu).2.symm) (h.obs_integral m ht).2.symm

end Stage
end Orient.Evo.Dyn
