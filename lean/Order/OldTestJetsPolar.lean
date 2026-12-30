import Order.OldTestJetsFit
import Order.ProperPolar

noncomputable section
open LJ LJ.Local Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

def polar (F : Plane × Plane) : ℂ := ⟨F.1 0+F.2 1,F.1 1-F.2 0⟩

def fitCap (l : ℝ) (F : Plane × Plane) :=
  cap (l/100) (frob (F-Rec.basisFit l (polar F).arg))

-- For small polar vector the first cap is off, independently of the angle.
private lemma degenerate {l : ℝ} (hl : 0 < l) {F : Plane × Plane} (h : ‖polar F‖ < l/2) :
    fitCap l F = 0 := by
  let θ := (polar F).arg
  have proj : (polar F).re*cos θ + (polar F).im*sin θ = ‖polar F‖ := by
    rw [← Complex.norm_mul_cos_arg (polar F),← Complex.norm_mul_sin_arg (polar F)]
    unfold θ
    linear_combination ‖polar F‖ * Real.cos_sq_add_sin_sq (polar F).arg
  have cost : frob (F-Rec.basisFit l θ)^2 =
      ‖F.1‖^2+‖F.2‖^2+2*l^2-2*l*‖polar F‖ := by
    rw [frob,Real.sq_sqrt (by positivity),← proj]
    simp [Rec.basisFit,polar,norm_sq_coord,rotP_apply0,rotP_apply1]
    linear_combination 2*l^2 * Real.sin_sq_add_cos_sq θ
  by_contra ne
  have b : frob (F-Rec.basisFit l θ) ≤ 2*(l/100) := cap_support (by positivity) ne
  have pos : 0 ≤ frob (F-Rec.basisFit l θ) := sqrt_nonneg _
  nlinarith only [pow_le_pow_left₀ pos b 2,cost,sq_nonneg ‖F.1‖,sq_nonneg ‖F.2‖,
    mul_lt_mul_of_pos_left h hl,sq_nonneg l]

private lemma inv_arg {X : Cloud} {R : ℝ} {d : ℕ} {g : Fun} (hr : 2 ≤ R)
    (h : polynomialArg X R d g) (low : (R^2)⁻¹ ≤ g id) :
    polynomialArg X R (invDegree (d+2) 8+2) (fun u => (g u)⁻¹) := by
  have rp : 0 < R := by linarith
  have p := lt_of_lt_of_le (by positivity) low
  have high : (g id)⁻¹ ≤ R^2 := (inv_anti₀ (by positivity) low).trans_eq (inv_inv _)
  have den : Bound X 8 g (R^(d+2)*g id) := by
    rw [pow_add,mul_assoc]
    exact h.2.weaken (le_mul_of_one_le_right (by positivity)
      ((inv_le_iff_one_le_mul₀' (by positivity)).mp low))
  refine ⟨h.1.inv₀ p.ne',(inverse hr p (h.1.eventually_ne p.ne') den).weaken ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left high (by positivity)

def Rot (X : Cloud) (R : ℝ) (d : ℕ) (θ : Map → ℝ) :=
  ∀ v : Plane, ‖v‖ ≤ R^2 → V X R d (fun u => rotP (θ u) v)

private lemma rotate {X : Cloud} {R : ℝ} {d : ℕ} {θ : Map → ℝ}
    (hr : 512 ≤ R) (c : polynomialArg X R d (fun u => cos (θ u)))
    (s : polynomialArg X R d (fun u => sin (θ u))) : Rot X R (d+2+1+1) θ := by
  intro v hv i
  have a := V.const X hv
  fin_cases i
  · simp only [Fin.zero_eta,rotP_apply0]
    exact (c.mul (a 0) hr).sub (s.mul (a 1) hr) (by linarith)
  · change polynomialArg X R _ (fun u => rotP (θ u) v 1)
    simp only [rotP_apply1]
    exact (s.mul (a 0) hr).add (c.mul (a 1) hr) (by linarith)

private lemma norm_arg {X : Cloud} {R : ℝ} {B : Map → Plane × Plane}
    (hr : 512 ≤ R) (a : V X R 5 (fun u => (B u).1)) (b : V X R 5 (fun u => (B u).2)) :
    let z := fun u => polar (B u)
    polynomialArg X R 6 (fun u => (z u).re) ∧ polynomialArg X R 6 (fun u => (z u).im) ∧
    polynomialArg X R 14 (fun u => ‖z u‖^2) := by
  intro z
  have r : 2 ≤ R := by linarith
  have re : polynomialArg X R 6 (fun u => (z u).re) := (a 0).add (b 1) r
  have im : polynomialArg X R 6 (fun u => (z u).im) := (a 1).sub (b 0) r
  refine ⟨re,im,?_⟩
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact (re.mul re hr).add (im.mul im hr) r

theorem polar_jets : ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (B : Map → Plane × Plane)
    (l : ℝ), R⁻¹ ≤ l → V X R 5 (fun u => (B u).1) → V X R 5 (fun u => (B u).2) →
    ((fun u => fitCap l (B u)) =ᶠ[𝓝 (id : Map)] fun _ => 0) ∨
      Rot X R d (fun u => (polar (B u)).arg) := by
  obtain ⟨e,root⟩ := root_jets 14
  refine ⟨6+(invDegree (e+2) 8+2)+1+2+1+1,?_⟩
  filter_upwards [root,eventually_ge_atTop (512:ℝ)] with R rt hr
  intro X B l low a b
  obtain ⟨re,im,sq⟩ := norm_arg (B := B) hr a b
  let z := fun u => polar (B u)
  have r : 1 ≤ R := by linarith
  have p : 0 < l := lt_of_lt_of_le (by positivity) low
  by_cases small : ‖z id‖ < l/2
  · left
    have cont : ContinuousAt (fun u => ‖z u‖) id := by
      simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),z] using
        Real.continuous_sqrt.continuousAt.comp sq.1
    exact (cont.eventually (gt_mem_nhds small)).mono fun _ h => degenerate p h
  right
  have lb : (R^2)⁻¹ ≤ ‖z id‖ := by
    refine le_trans ?_ (le_of_not_gt small)
    refine le_trans ?_ (div_le_div_of_nonneg_right low zero_le_two)
    rw [div_eq_mul_inv,← mul_inv,pow_two]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have sqb : (R^14)⁻¹ ≤ ‖z id‖^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) lb 2)
    rw [inv_pow,← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ r (by decide))
  have norm : polynomialArg X R e (fun u => ‖z u‖) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),z] using rt X _ sq sqb
  have inv := inv_arg (by linarith) norm lb
  have near := norm.1.eventually_ne (lt_of_lt_of_le (by positivity) lb).ne'
  have eq {g h : Fun} {d} (b : polynomialArg X R d g) (e : g =ᶠ[𝓝 (id : Map)] h) :
      polynomialArg X R d h := ⟨b.1.congr e,b.2.congr e⟩
  refine rotate hr (eq (re.mul inv hr) ?_) (eq (im.mul inv hr) ?_)
  · filter_upwards [near] with u hu
    change (z u).re * ‖z u‖⁻¹ = cos (z u).arg
    rw [← Complex.norm_mul_cos_arg (z u),mul_comm,inv_mul_cancel_left₀ hu]
  filter_upwards [near] with u hu
  change (z u).im * ‖z u‖⁻¹ = sin (z u).arg
  rw [← Complex.norm_mul_sin_arg (z u),mul_comm,inv_mul_cancel_left₀ hu]

end Orient.Swap.Jet.OldTest
