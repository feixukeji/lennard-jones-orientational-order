import Orient.Vib.Coupling

/-! Comparison on an orthogonal band of block averages. Splitting four
dyadic levels at once gives a geometric majorant with ratio one half,
uniformly through the crossover between the mass and the edge bound. -/
noncomputable section
open MeasureTheory Orient.Couple Finset Orient.Vib.Cpl
open scoped RealInnerProductSpace
namespace Orient.Vib.FinVol

variable {d e k : ℕ} (U : Law d k) (V : Law e k)

structure Band (k : ℕ) where
  n : ℕ
  dir : Fin n → Vec k

namespace Band
variable (b : Band k)

def power (z : Vec d) := ∑ i, ⟪U.A (b.dir i),z⟫^2
def avg := ∫ z, b.power U z ∂U.P

def Dual (B : ℝ) :=
  ∃ c : Fin b.n → ℝ, (∑ i, c i) ≤ B ∧
    ∀ i, 0 ≤ c i ∧ U.dual (c i) (b.dir i)

lemma integrable : Integrable (b.power U) U.P :=
  integrable_finsetSum _ fun i _ => (coord_L2 U.smooth U.gibbs (U.A (b.dir i))).integrable_sq

variable {U V b} {J : Plan d e} {B : ℝ}

lemma Dual.bound (bl : BrascampLieb) (h : b.Dual U B) : b.avg U ≤ B := by
  obtain ⟨c,e,h⟩ := h
  unfold avg power
  rw [integral_finsetSum _ (fun i _ => (coord_L2 U.smooth U.gibbs (U.A (b.dir i))).integrable_sq)]
  exact (sum_le_sum fun i _ => Law.second bl (h i).1 (h i).2).trans e

private lemma polarized (hj : Coupled U.P V.P J) (b : Band k) (t : ℝ) :
    2*t*(b.avg U-b.avg V) ≤ (∫ z, energy U V b.dir z ∂J) + 2*t^2*(b.avg U + b.avg V) := by
  have a : Integrable (fun z : Sample d e => b.power U z.1) J :=
    (fst_mp hj).integrable_comp_of_integrable (b.integrable U)
  have c : Integrable (fun z : Sample d e => b.power V z.2) J :=
    (snd_mp hj).integrable_comp_of_integrable (b.integrable V)
  have e (z : Sample d e) : 2*t*(b.power U z.1-b.power V z.2) ≤
      energy U V b.dir z + 2*t^2*(b.power U z.1+b.power V z.2) := by
    unfold power energy
    rw [← sum_sub_distrib,← sum_add_distrib (s := univ),mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    let x := ⟪U.A (b.dir i),z.1⟫
    let y := ⟪V.A (b.dir i),z.2⟫
    change 2*t*(x^2-y^2) ≤ (x-y)^2+2*t^2*(x^2+y^2)
    linarith only [sq_nonneg (x-y-t*(x+y)),sq_nonneg (t*(x-y))]
  have q := integral_mono ((a.sub c).const_mul _) ((Box.energy_int hj _).add
    ((a.add c).const_mul _)) e
  simp only [Pi.add_apply,Pi.sub_apply] at q
  have i : Integrable (fun z : Sample d _ => b.power U z.1 + b.power V z.2) J := a.add c
  rw [integral_const_mul,integral_sub a c,integral_add (Box.energy_int hj _)
    (i.const_mul _),integral_const_mul,integral_add a c,
    first_marginal hj _ (b.integrable U),second_marginal hj _ (b.integrable V)] at q
  exact q

lemma sq_diff (bl : BrascampLieb) (hj : Coupled U.P V.P J) (hb : 0 < B)
    (hu : b.Dual U B) (hv : b.Dual V B) :
    (b.avg U-b.avg V)^2 ≤ 4*B*(∫ z, energy U V b.dir z ∂J) := by
  let t := (b.avg U-b.avg V)/(4*B)
  have a := (polarized hj b t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hu.bound bl) (hv.bound bl)) (by positivity)))
  unfold t at a
  field_simp at a
  linarith

end Band

/-- `q = 2^j`, so the block side is comparable to `r / q^4`. -/
def variance (q y : ℝ) := min 1 (q^8/y^4)
def cost (q y : ℝ) := min (1/q^8) (1/y^4)

variable {q r y : ℝ}

lemma band_rate (hq : 1 ≤ q) (hr : q^4 ≤ r) (hy : 1 ≤ y) :
    variance q y * cost q y * decay r y ≤ 2/(q*y^5)^2 := by
  have p : 0 < y := by linarith
  have u : 0 < q := by linarith
  have f : 0 < r := lt_of_lt_of_le (by positivity) hr
  have a : q^6 ≤ r * Real.sqrt r := by
    rw [show q^6 = q^4*q^2 by ring]
    exact mul_le_mul hr (Real.le_sqrt (sq_nonneg _) f.le |>.mpr
      (by rw [← pow_mul]; exact hr)) (sq_nonneg _) f.le
  unfold variance cost decay
  rw [mul_add,show 2/(q*y^5)^2 = 1/(q*y^5)^2 + 1/(q*y^5)^2 by ring]
  apply add_le_add
  · calc
      _ ≤ 1 * (1/q^8) * (1/y^12) := by gcongr <;> exact min_le_left _ _
      _ ≤ _ := by
        field_simp
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ hy)
  rcases le_total y (q^2) with h|h
  · calc
      _ ≤ 1*(1/q^8)*(1/(q^6*y^4)) := by gcongr <;> exact min_le_left _ _
      _ ≤ _ := by
        field_simp
        simpa only [← pow_mul] using pow_le_pow_left₀ p.le h 6
  calc
    _ ≤ q^8/y^4*(1/y^4)*(1/(q^6*y^4)) := by gcongr <;> exact min_le_right _ _
    _ ≤ _ := by
      field_simp
      simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg q) h 2

end Orient.Vib.FinVol
