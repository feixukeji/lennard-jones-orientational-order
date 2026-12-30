import SunHu.Contraction

/-! Uniformization of a bounded jump process. Power series for
Poisson mixtures, including the unbounded jump-count observable. -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SunHu.Evo

def egf (f : ℕ → ℝ) (x : ℝ) := ∑' i, x^i / i.factorial * f i
def weight (x : ℝ) (i : ℕ) := exp (-x) * (x^i / i.factorial)
def mix (f : ℕ → ℝ) (x : ℝ) := exp (-x) * egf f x
def Growth (f : ℕ → ℝ) (M A : ℝ) := ∀ i, |f i| ≤ M*A^i

variable {f g : ℕ → ℝ} {M A : ℝ}

theorem weight_pos {x : ℝ} (h : 0 ≤ x) (n : ℕ) : 0 ≤ weight x n := by
  unfold weight; positivity

theorem weight_sum (x : ℝ) : HasSum (weight x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (exp (-x))
  rw [←Real.exp_eq_exp_ℝ,←exp_add,neg_add_cancel,exp_zero] at h
  exact h

theorem mix_sum (f : ℕ → ℝ) (x : ℝ) :
    mix f x = ∑' n, weight x n*f n := by
  unfold mix weight egf
  simp_rw [mul_assoc]
  rw [tsum_mul_left]

theorem mix_zero (f : ℕ → ℝ) : mix f 0 = f 0 := by
  rw [mix_sum,tsum_eq_single 0]
  · simp [weight]
  · intro n ne
    simp [weight,ne]

theorem Growth.major (h : Growth f M A) (_hA : 0 ≤ A)
    {x u : ℝ} (hx : |x| ≤ u) (n : ℕ) :
    ‖x^n/n.factorial * f n‖ ≤ M*((u*A)^n/n.factorial) := by
  have hm : 0 ≤ M := by simpa using (abs_nonneg _).trans (h 0)
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ))]
  apply (mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)) (h n)
      (abs_nonneg _) (by have := (abs_nonneg _).trans hx; positivity)).trans
  rw [mul_pow]; exact le_of_eq (by ring)

theorem Growth.sum (h : Growth f M A) (hA : 0 ≤ A) (x : ℝ) :
    Summable (fun n => x^n/n.factorial * f n) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|x| *A)).mul_left M)
    (h.major hA le_rfl)

theorem Growth.shift (h : Growth f M A) : Growth (fun i => f (i+1)) (M*A) A := by
  intro i
  simpa only [pow_succ',mul_assoc] using h (i+1)

theorem Growth.weighted (h : Growth f M A) (hA : 0 ≤ A) (x : ℝ) :
    Summable (fun n => weight x n*f n) := by
  simpa only [weight,mul_assoc] using (h.sum hA x).mul_left (exp (-x))

theorem Growth.derivative (h : Growth f M A) (hA : 0 ≤ A) (x : ℝ) :
    HasDerivAt (egf f) (egf (fun i => f (i+1)) x) x := by
  let b := |x| + 1
  let F (i : ℕ) (y : ℝ) := y^i/i.factorial * f i
  let G : ℕ → ℝ → ℝ := fun i y => match i with
    | 0 => 0
    | j+1 => y^j/j.factorial * f (j+1)
  let U : ℕ → ℝ := fun i => match i with
    | 0 => 0
    | j+1 => M*A*((b*A)^j/j.factorial)
  have d (i : ℕ) (y : ℝ) : HasDerivAt (F i) (G i y) y := by
    cases i with
    | zero => simpa [F,G] using hasDerivAt_const y (f 0)
    | succ j =>
      apply (((hasDerivAt_pow (j+1) y).div_const _).mul_const _).congr_deriv
      dsimp [G]
      rw [Nat.factorial_succ,Nat.cast_mul]
      field_simp
  have s : Summable U := (summable_nat_add_iff 1).mp
    ((Real.summable_pow_div_factorial (b*A)).mul_left (M*A))
  have e (i : ℕ) (y : ℝ) (hy : y ∈ Ioo (-b) b) : ‖G i y‖ ≤ U i := by
    cases i with
    | zero => simp [G,U]
    | succ i => exact h.shift.major hA (abs_lt.mpr hy).le i
  have hx : x ∈ Ioo (-b) b := abs_lt.mp (by unfold b; linarith)
  have w := hasDerivAt_tsum_of_isPreconnected (g:=F) (g':=G) s isOpen_Ioo
    isPreconnected_Ioo (fun i y _ => d i y) e hx (h.sum hA x) hx
  have u : Summable fun i => G i x := (summable_nat_add_iff 1).mp (h.shift.sum hA x)
  rw [u.tsum_eq_zero_add,show G 0 x = 0 by rfl,zero_add] at w
  exact w

theorem Growth.mix_deriv (h : Growth f M A) (hA : 0 ≤ A) (L t : ℝ) :
    HasDerivAt (fun s => mix f (L*s))
      (L * (mix (fun i => f (i+1)) (L*t) - mix f (L*t))) t := by
  have a : HasDerivAt (mix f) (mix (fun i => f (i+1)) (L*t)-mix f (L*t)) (L*t) := by
    apply (((hasDerivAt_id' (L*t)).neg.exp).mul (h.derivative hA (L*t))).congr_deriv
    simp only [mix,Pi.neg_apply]; ring
  exact (a.comp t ((hasDerivAt_id' t).const_mul L)).congr_deriv (by ring)

theorem mix_const (x c : ℝ) : mix (fun _ => c) x = c := by
  rw [mix_sum,tsum_mul_right,(weight_sum x).tsum_eq,one_mul]

theorem mix_geometric (x c : ℝ) : mix (fun n => c^n) x = exp ((c-1)*x) := by
  have a (i : ℕ) : x^i / i.factorial * c^i = (x*c)^i/i.factorial := by
    rw [mul_pow]; ring
  unfold mix egf
  simp_rw [a]
  rw [(NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,←Real.exp_eq_exp_ℝ,←exp_add]
  ring_nf

theorem Growth.add_mix {N : ℝ} (h : Growth f M A) (u : Growth g N A) (a : 0 ≤ A) (x : ℝ) :
    mix (fun i => f i+g i) x = mix f x + mix g x := by
  simp only [mix_sum,mul_add]
  exact (h.weighted a x).tsum_add (u.weighted a x)

theorem Growth.le_mix {B N : ℝ} (h : Growth f M A) (u : Growth g N B)
    (a : 0 ≤ A) (b : 0 ≤ B) {x : ℝ} (p : 0 ≤ x) (k : ∀ i, f i ≤ g i) :
    mix f x ≤ mix g x := by
  rw [mix_sum,mix_sum]
  exact (h.weighted a x).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (k i) (weight_pos p i)) (u.weighted b x)

end SunHu.Evo

