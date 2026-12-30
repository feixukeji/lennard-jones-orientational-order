import Orient.Swap.Channel

/-! Lemma 8.1: integrate a logarithmic loss without a lower bound on
the mass of the old selection. `P` bounds smooth log factors, `v` is
the log reference mass, and `g` is the target exponent. -/
noncomputable section
open LJ MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap

def threshold (P v g : ℝ) := 2*(|P| + 1 + v + |g|)

def logCost (Q P v g : ℝ) (m : ℕ) (M : ℝ) :=
  Q*(1 + threshold P v g)^m*M + Q*2^m*m.factorial

lemma log_tail {Q P x v g : ℝ} {m : ℕ} (hq : 0 ≤ Q) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Q*(1+max 0 (P - Real.log x))^m*x ≤
      Q*(1+threshold P v g)^m*x + Q*2^m*m.factorial*Real.exp (g-v) := by
  have ht : 0 ≤ threshold P v g := by unfold threshold; positivity
  rcases hx.eq_or_lt with e | pos
  · rw [← e,mul_zero,mul_zero,zero_add]
    positivity
  by_cases l : P - Real.log x ≤ threshold P v g
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have := max_le ht l
    gcongr
  have lt := lt_of_not_ge l
  rw [max_eq_right (ht.trans lt.le)]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  let u := (1+(P-Real.log x))/2
  have hu : 0 ≤ u := by unfold u; linarith
  have hp := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp
    (Real.pow_div_factorial_le_exp u hu m)
  have e : Real.exp u*x ≤ Real.exp (g-v) := by
    rw [← Real.exp_log pos,← Real.exp_add,Real.exp_le_exp]
    unfold u
    unfold threshold at lt
    linarith [le_abs_self P,neg_le_abs g]
  calc
    _ = Q*(2^m*u^m)*x := by rw [← mul_pow,show 2*u = 1+(P-Real.log x) by unfold u; ring]
    _ ≤ Q*(2^m*(Real.exp u*m.factorial))*x := by gcongr
    _ = Q*2^m*m.factorial*(Real.exp u*x) := by ring
    _ ≤ _ := by gcongr

def logVolume (k : ℕ) (B : Set Plane) := (2:ℝ)^k*(volume B).toReal

lemma mass_log {k : ℕ} {B S : Set Plane} {Q P g M : ℝ} {m : ℕ}
    {f d : Cloud → ℝ} (hB : volume B ≠ ⊤) (hq : 0 ≤ Q) (hm : 0 ≤ M)
    (hf : ∀ A, 0 ≤ f A) (supp : ∀ A, ¬ (∀ x ∈ A, x.1 ∈ B) → f A = 0)
    (der : ∀ A, d A ≤ Q*(1+max 0 (P - Real.log (f A)))^m*f A)
    (base : integrate k B (fun A => ENNReal.ofReal (f A)) ≤
      ENNReal.ofReal (M*Real.exp g)) :
    integrate k S (fun A => ENNReal.ofReal (d A)) ≤
      ENNReal.ofReal (logCost Q P (logVolume k B) g m M * Real.exp g) := by
  let v := logVolume k B
  have hv : 0 ≤ v := by unfold v logVolume; positivity
  let b := Q*2^m*m.factorial*Real.exp (g-v)
  let a := Q*(1+threshold P v g)^m
  have ha : 0 ≤ a := by unfold a threshold; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  let F := fun A => ENNReal.ofReal (f A)
  refine (mass_cut (B := B) (g := fun A => ENNReal.ofReal a * F A + ENNReal.ofReal b)
    (fun A => ?_)).trans ?_
  · split
    · unfold F
      rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_add (mul_nonneg ha (hf A)) hb]
      exact ENNReal.ofReal_le_ofReal ((der _).trans (log_tail hq hv (hf _)))
    next hn =>
      have l := der A
      rw [supp A hn,mul_zero] at l
      exact (ENNReal.ofReal_of_nonpos l).le
  rw [mass_plus k B (fun A => ENNReal.ofReal a * F A),mass_scale ENNReal.ofReal_ne_top]
  have e : integrate k B (fun _ => ENNReal.ofReal b) =
      ENNReal.ofReal b * ENNReal.ofReal (Real.exp v) := by
    simpa only [v,logVolume,mul_one,mass_one k hB] using
      mass_scale (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top k B (fun _ => 1)
  rw [e]
  refine (add_le_add_left (mul_le_mul_right base _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold b
  rw [mul_assoc (Q*2^m*m.factorial),← Real.exp_add,sub_add_cancel]
  unfold a v logCost
  ring

end Orient.Swap
