import Orient.Vib.Ideal
import Orient.Vib.Integrate

/-! The finite hypotheses used by both vibrational blocks. -/
noncomputable section
open Filter Set Orient.Concrete
namespace Orient.Vib

/-- Low-mass point variance and high-mass difference of normalized traces.
The parameter of `trace` is half the square of the mass. -/
def Traces (r : Run) (J : Set ℝ) :=
  ∀ V, ReferenceInput r V → ∀ k x, x ∈ J → ∀ M, r.a.M 0 ≤ M → 100*2^k ≤ M →
    ∀ L ≥ M, TracePair (base (r.convexEnergy V k x L))
      (base (r.convexEnergy V k x M)) (r.a.C/4)

theorem control {a : Params} {U : Correction} {J : Set ℝ} (c : a.Cold) (ha : Numeric a)
    (m : ∀ x ∈ J, Margin a x) (t : Traces (D.run a U) J) : TorusControl (D.run a U) J := by
  intro V hv k x hx M hm hk L hl
  have d := t V hv k x hx M hm hk L hl
  obtain ⟨_,_,reg,_⟩ := hv.1
  have p := (size ha 0).2.2.trans_le hm
  have w := trace_integrate p hl (base_weight (m x hx) reg k L) (base_weight (m x hx) reg k M)
    (div_nonneg c.2.1.le (by norm_num)) d
  rw [show 4*(a.C/4) = a.C by ring] at w
  rw [mass_eq,mass_eq]
  exact w

def FiniteBounds := Uniform D fun r _ =>
  ∃ J B, (∀ x ∈ J, Margin r.a x) ∧ Traces r J ∧ Responses r J B

theorem stability_of_finite (h : FiniteBounds) : BranchStability D := by
  intro _ _ w
  filter_upwards [h w] with a ha
  intro n v c U hu
  obtain ⟨J,B,m,t,d⟩ := ha n v c U hu
  have z : Estimates (D.run a U) J B := ⟨d,control c n m t⟩
  exact z.stability c

end Orient.Vib
