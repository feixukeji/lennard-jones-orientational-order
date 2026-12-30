import SunHu.Poisson
import SunHu.Gain

/-! Local jump algebra. No density is divided out, including the common
exterior weight when some frozen bits have zero probability. -/
open MeasureTheory Real Finset
noncomputable section
namespace SunHu.Jump

def exitRate (r p : ℝ) := r*p/(1+p)

theorem exit_range {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) :
    0 ≤ exitRate r p ∧ exitRate r p ≤ r ∧ (1 ≤ p → r/2 ≤ exitRate r p) := by
  have e : 0 < 1+p := by linarith
  unfold exitRate
  refine ⟨by positivity,(div_le_iff₀ e).mpr (by linarith),?_⟩
  intro h
  rw [le_div_iff₀ e]
  nlinarith

/-- Cells may have different fresh measures and their masses may vanish.
The cutoff is needed only in a channel with positive preliminary weight. -/
theorem exits {ι D : Type*} [Fintype ι] [MeasurableSpace D]
    (r : ℝ) (u θ : ι → ℝ) (ν : ι → Measure D) (v : ι → D → ℝ)
    (hu : ∀ i, 0 ≤ u i)
    (valid : ∀ i, 0 < u i → θ i = 1 ∧ 0 < ∫ x, v i x ∂ν i) :
    let p := ∑ i, u i
    (∑ i, ∫ x, r*(u i/(1+p)) * (θ i/(∫ y, v i y ∂ν i)) * v i x ∂ν i)
      = exitRate r p := by
  intro p
  have e (i) : (∫ x, r*(u i/(1+p)) * (θ i/(∫ y, v i y ∂ν i)) * v i x ∂ν i) =
      r*u i/(1+p) := by
    rw [integral_const_mul]
    rcases (hu i).eq_or_lt with z|a
    · simp [←z]
    obtain ⟨b,c⟩ := valid i a
    rw [b,mul_assoc,div_mul_cancel₀ _ c.ne',mul_one,mul_div_assoc]
  simp_rw [e]
  rw [←sum_div,←mul_sum]
  rfl

def density (Q Γ H S t : ℝ) := Q*Γ*exp (H-t*S)
def kernel (r u θZ v Γ h : ℝ) := r*u*θZ*v*Γ*exp h
def incoming (r u θZ v Γ h t ΔS ΔH : ℝ) :=
  r*u*θZ*v*Γ*exp (h-t*ΔS)*exp ΔH

theorem forward (Q old new Ho Hn So Sn t r u θZ v h : ℝ) :
    density Q new Hn Sn t * incoming r u θZ v old h t (So-Sn) (Ho-Hn) =
      density Q old Ho So t * kernel r u θZ v new h := by
  unfold density incoming kernel
  have e : exp (Hn-t*Sn) * exp (h-t*(So-Sn)) * exp (Ho-Hn) =
      exp (Ho-t*So) * exp h := by
    rw [←exp_add,←exp_add,←exp_add]
    ring_nf
  linear_combination (Q*old*new*r*u*θZ*v)*e

theorem derivative {U : ℝ → ℝ} {t I : ℝ} (hu : HasDerivAt U I t)
    (Q Γ J S : ℝ) :
    HasDerivAt (fun t => density Q Γ (J+U t) S t)
      (density Q Γ (J+U t) S t * (I-S)) t := by
  have a := ((hu.const_add J).sub ((hasDerivAt_id' t).mul_const S)).exp.const_mul (Q*Γ)
  simpa only [Pi.sub_apply,one_mul,density,mul_assoc] using a

/-- Smooth increment replacement and exit loss in the zeroth order
bound. H is the full current exponent J+Uⱼ. -/
theorem compare {Ho Hn hA hD base E rate t So Sn : ℝ}
    (a : |Ho-base-hA| ≤ E) (d : |Hn-base-hD| ≤ E)
    (e : |So-Sn| ≤ rate) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exp (hD-t*(So-Sn)) * exp (Ho-Hn) ≤ exp (2*E+rate) * exp hA := by
  have f := abs_le.mp (show |t*(So-Sn)| ≤ rate by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans e)
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith [(abs_le.mp a).2,(abs_le.mp d).1]

/-- No lower estimate on the selected old mass is required. -/
theorem integrated {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {f g : A → ℝ} {L E rate Z u : ℝ}
    (hZ : 0 < Z) (hu : 0 ≤ u)
    (pos : ∀ᵐ x ∂ν, 0 ≤ f x)
    (ig : Integrable g ν)
    (pointwise : ∀ᵐ x ∂ν, f x ≤ u/Z*exp (2*E+rate)*g x)
    (masses : (∫ x, g x ∂ν) ≤ exp (-L)*Z) :
    (∫ x, f x ∂ν) ≤ u*exp (2*E+rate-L) := by
  apply (integral_mono_of_nonneg pos (ig.const_mul _) pointwise).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left masses (by positivity : 0 ≤ u/Z*exp (2*E+rate))).trans
  rw [sub_eq_add_neg,exp_add]
  apply le_of_eq
  field_simp
  rw [exp_add (2*E+rate),exp_add]
  ring

end SunHu.Jump

