import SunHu.SharpEnergy
import LJLocal.GenMin

/-! Normalization of the pure-power minorant in the companion
library for §4.1. The coefficient at the origin is the full integral. -/
open LJ LJ.Low MeasureTheory Real
open scoped FourierTransform
noncomputable section
namespace SunHu.Defect.Kernel

theorem minor_of_pure (h : Gen.PureMinorants) (p : Powers) : Nonempty (Minor p) := by
  have q : 1 < p.m/2 := by linarith [p.hm,p.hn]
  obtain ⟨H,k,b,⟨C,v⟩,_,_,e,t⟩ := h _ q
  rw [show 2*(p.m/2) = p.m by ring] at b v e t
  refine ⟨⟨H,k,b,|C|+1,by positivity,?_,?_,?_⟩⟩
  · intro x
    exact (v x).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C])
      (rpow_nonneg (by positivity) _))
  · rw [e,Powers.k₀];ring
  · rw [Real.fourier_eq] at t
    simp only [inner_zero_right,neg_zero,AddChar.map_zero_eq_one,one_smul,
      integral_complex_ofReal,Complex.ofReal_inj] at t
    exact t

end SunHu.Defect.Kernel
