import SunHu.PeriodCoercive

/-! Uniform second moment and setwise local subsequences for the
unrestricted periodic gas as the period goes to infinity. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Topology Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

theorem absorb_mean {Q : Measure Config} [IsProbabilityMeasure Q]
    {a : ℝ} (C : ℝ) (m : Integrable (fun X => N X^2) Q) :
    2*a*C*(∫ X, N X ∂Q) ≤ a^2*(∫ X, N X^2 ∂Q)+C^2 := by
  have i := ((memLp_two_iff_integrable_sq meas_N.aestronglyMeasurable).mpr m).integrable
    (by norm_num)
  have e : (∫ X, 2*a*C*N X ∂Q) ≤ ∫ X, a^2*N X^2 + C^2 ∂Q := by
    apply integral_mono (i.const_mul _) ((m.const_mul _).add (integrable_const _))
    intro X
    change 2*a*C*N X ≤ a^2*N X^2+C^2
    linarith [sq_nonneg (a*N X-C)]
  rw [integral_add (m.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at e
  exact e

theorem moment_bound (p : Powers) {β : ℝ} (hb : 0 < β) (μ : ℝ) :
    ∃ K : ℝ, ∀ c : Cell, 40 ≤ c.R → ∀ Q : Measure Config, Stationary Q →
      InCell p β μ c Q →
      Integrable (fun X => N X^2) Q ∧ (∫ X, N X^2 ∂Q) ≤ K := by
  obtain ⟨a,B,D,C,ap,_,_,_,h⟩ := cost_load p hb μ
  let F := D*(∫ x, dcy 3 x)+C
  let b := (size (tile 1)).toReal/β+B
  refine ⟨(2*a*b+F^2)/a^2,?_⟩
  intro c r Q st data
  let := st.prob
  have v := data.finite_second hb r
  have i := ((memLp_two_iff_integrable_sq meas_N.aestronglyMeasurable).mpr v).integrable
    (by norm_num)
  let U := reduced c.W (tile 1)
  have d := divide (inside_unit r)
  let G := fun X : Config => max (expense p c.R β μ U (tile 1) (X.inn c.W.carrier)) 0
  have w : Integrable G Q ∧ (∫ X, G X ∂Q) ≤ (size (tile 1)).toReal :=
    data.expense_bound st d
  have j : Integrable load Q ∧ ∫ X, load X ∂Q =
      (∫ X, N X ∂Q)*(∫ x, dcy 3 x) := dcy_integral st i _ (by norm_num)
  have f₁ : Integrable (fun X => G X/β + B) Q :=
    (w.1.div_const _).add (integrable_const _)
  have f₂ : Integrable (fun X => G X/β + B+D*load X) Q := f₁.add (j.1.const_mul _)
  have e : (∫ X, a*N X^2 ∂Q) ≤ ∫ X, G X/β+B+D*load X+C*N X ∂Q := by
    apply integral_mono_ae (v.const_mul _) (f₂.add (i.const_mul _))
    exact (good_ae st i).mono (h c r U d)
  rw [integral_add f₂ (i.const_mul _),integral_add f₁ (j.1.const_mul _),
    integral_add (w.1.div_const _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_div,integral_const,probReal_univ,one_smul,j.2] at e
  have x : a*(∫ X, N X^2 ∂Q) ≤ b+F*(∫ X, N X ∂Q) := by
    unfold b F
    linarith [div_le_div_of_nonneg_right w.2 hb.le]
  refine ⟨v,?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos ap)]
  linarith [mul_le_mul_of_nonneg_left x ap.le,absorb_mean (a:=a) F v]

theorem gas_limit {p : Powers} {β μ : ℝ} {Q : ℕ → Measure Config} {cells : ℕ → Cell}
    (h : ∀ j, InCell p β μ (cells j) (Q j)) (s : ∀ j, Stationary (Q j))
    (r : ∀ j, 40 ≤ (cells j).R) (large : Tendsto (fun j => (cells j).R) atTop atTop)
    (bp : 0 < β) :
    Uniform Q (fun X => N X^2) ∧ Comparison Q p β μ ∧
      ∃ (φ : ℕ → ℕ) (P : Measure Config), StrictMono φ ∧ GibbsState p.m p.n β μ P ∧
        Stationary P ∧ LocalLimit (Q ∘ φ) P := by
  obtain ⟨K,t⟩ := moment_bound p bp μ
  have m : Uniform Q (fun X => N X^2) := ⟨K,fun j => t _ (r j) _ (s j) (h j)⟩
  have c := comparison h s (first_uniform s m) large bp
  exact ⟨m,c,extract_gibbs s m bp c⟩

end SunHu.Period

