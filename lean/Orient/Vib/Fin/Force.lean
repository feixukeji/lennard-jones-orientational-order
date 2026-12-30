import Orient.Vib.Fin.WallMoment
import Orient.Vib.Fin.Growth

/-! Polynomial moments of the first two radial derivatives of a wall,
uniformly in the quadratic continuation. -/
noncomputable section
open MeasureTheory Real Set Orient.Vib.Cpl
namespace Orient.Vib.FinVol

theorem force_moment (tr : MidpointTransport) (bl : BrascampLieb) (p : ℕ) (hp : p ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ {d k : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}
      {L : Vec d →L[ℝ] Vec k} {c b : ℝ}, WallChart P L c →
      SmoothEnergy K → Boltzmann K P → 3/4 < c → c < 1 → 0 ≤ b →
      (∀ i x v, (coord L i v)^2 ≤ b*fderiv ℝ (fderiv ℝ K) x v v) →
      Budget P (fun u => Radial.strength c ‖L u‖ ^ p) (A*exp (-1/(288*b))) := by
  obtain ⟨D,hD,r⟩ := Radial.strength_bound p
  refine ⟨D * exp 32 * 16 * 8,by positivity,?_⟩
  intro d k K P L c b q hk hP hc e hb dual
  have u := q.moment tr bl hk hP hc e hb dual (by norm_num : (0:ℝ) < 1/2)
  let S := {x | 1/2 ≤ ‖L x‖}
  have m : MeasurableSet S := measurableSet_le measurable_const L.continuous.norm.measurable
  let f := fun x => exp (Radial.cut c ‖L x‖/2)
  have w : Budget P (S.indicator f)
      (exp (dimensionCost k)*2^k * (8*exp (-1/(288*b)))) := by
    refine ⟨(integrable_indicator_iff m).mpr u.1,?_⟩
    rw [integral_indicator m,show -1/(288*b) = -(1/2/2/3)^2/(2*b) by
      rw [div_eq_mul_inv,div_eq_mul_inv _ (2*b),mul_inv,mul_inv]; ring]
    exact u.2
  have h (x) : Radial.strength c ‖L x‖ ^ p ≤ D*S.indicator f x := by
    by_cases a : x ∈ S
    · rw [indicator_of_mem a]; exact r c e _
    rw [indicator_of_notMem a,mul_zero,Radial.strength_flat hc e
      (le_of_not_ge a),zero_pow hp]
  have a : Continuous (Radial.strength c) :=
    ((Radial.smooth e).continuous_deriv (by norm_num)).add
      ((contDiff_succ_iff_deriv (n := 1) |>.mp (Radial.smooth e)).2.2.continuous_deriv_one)
  have j := (w.mul hD.le).1.mono_nonneg
    ((a.comp L.continuous.norm).pow p).aestronglyMeasurable
    (.of_forall fun x => pow_nonneg (Radial.positive e _) _) (.of_forall h)
  refine ((w.mul hD.le).major j h).mono ?_
  have g : (2:ℝ)^k ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    q.dim).trans_eq (by norm_num)
  have l : dimensionCost k ≤ 32 := by unfold dimensionCost; linarith
  calc
    _ ≤ D*(exp 32*16*(8*exp (-1/(288*b)))) := by gcongr
    _ = _ := by ring

end Orient.Vib.FinVol
