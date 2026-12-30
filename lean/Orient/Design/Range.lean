import Orient.Blocks

noncomputable section
open LJ LJ.Exp Set
namespace Orient.Concrete

-- (8.4) a simultaneous majorant, including the volume exponent.
def fee (a : Params) (i : ℕ) :=
  a.C * a.δ i * (1+a.C*a.β+7*a.normBudget)^7 * (a.R i : ℝ)^56

-- Table 1, last row: purely numerical requirements, independent of any correction.
structure Numeric (a : Params) : Prop where
  big : 1 ≤ a.C
  cold : 2*a.C ≤ a.β
  log : a.C ≤ Real.log a.β
  base : 4 ≤ a.B
  reserve : a.normBudget ≤ 1
  step : ∀ i, i+1 ≤ a.scale i
  span : ∀ i : ℕ, (i+1:ℝ)*(i+2) ≤ 2*a.R i
  lo : Real.log a.β + a.C ≤ a.β*(a.μ - Exp.muT a.w.m a.w.n a.tlo)
  hi : a.μ ≤ Exp.muT a.w.m a.w.n a.thi
  pos : ∀ t ∈ Icc a.tlo a.thi, 1 ≤ a.C*ell a.w.m a.w.n t
  lip' : ∀ t ∈ Icc a.tlo a.thi, ∀ u ∈ Icc a.tlo a.thi,
    2*|ell a.w.m a.w.n t - ell a.w.m a.w.n u| ≤
      Real.sqrt a.C*|Exp.muT a.w.m a.w.n t - Exp.muT a.w.m a.w.n u|
  slower : a.c ≤ a.d
  shift : ∀ i, a.R i * (4*a.C^2*Real.exp (-a.c*a.β)^(i+1)) ≤
    min a.lam (a.c*a.τ/(16*a.C))
  fees : ∀ i, fee a i ≤ a.drift i ∧ fee a i ≤
    a.normBudget * (1/2:ℝ)^(i+2) / 4

lemma Numeric.lip {a : Params} (h : Numeric a) (t : ℝ) (ht : t ∈ Icc a.tlo a.thi)
    (u : ℝ) (hu : u ∈ Icc a.tlo a.thi) :
    2*|ell a.w.m a.w.n t - ell a.w.m a.w.n u| ≤
      a.C*|Exp.muT a.w.m a.w.n t - Exp.muT a.w.m a.w.n u| :=
  (h.lip' t ht u hu).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_self_iff.mpr (Or.inr h.big)) (abs_nonneg _))

end Orient.Concrete
