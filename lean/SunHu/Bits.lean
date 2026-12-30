import SunHu.Scales

/-! Probability normalization and entropy of the auxiliary bits,
(2.8) and §5.3. Enforced walls need only hold on the actual support. -/
open Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Bits

variable {ι : Type*} [Fintype ι]

def entropy (q : ι → ℝ) := -∑ i, q i * log (q i)

theorem entropy_le {q p : ι → ℝ} {L : ℝ} (hq : ∀ i, 0 ≤ q i)
    (norm : ∑ i, q i = 1) (hp : ∀ i, 0 ≤ p i)
    (abscont : ∀ i, 0 < q i → 0 < p i) (mass : ∑ i, p i ≤ exp L) :
    entropy q + ∑ i, q i * log (p i) ≤ L := by
  have h (i : ι) :
      q i * log (p i) - q i * log (q i) - q i*L ≤ p i/exp L - q i := by
    rcases (hq i).eq_or_lt with z|a
    · rw [←z,zero_mul,zero_mul,zero_mul,sub_zero,sub_zero,sub_zero]
      exact div_nonneg (hp i) (exp_pos L).le
    have b := abscont i a
    have e := log_le_sub_one_of_pos (div_pos (div_pos b (exp_pos L)) a)
    rw [log_div (by positivity) a.ne',log_div b.ne' (exp_pos L).ne',log_exp] at e
    have f := mul_le_mul_of_nonneg_left e a.le
    rw [mul_sub (q i) (_ / q i),mul_div_cancel₀ _ a.ne'] at f
    linarith
  have e := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,sum_sub_distrib,←sum_div,norm] at e
  unfold entropy
  linarith [div_le_one_of_le₀ mass (exp_pos L).le]

theorem code {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (norm : ∑ i, q i = 1)
    (length : ι → ℕ) (kraft : ∑ i, (2:ℝ)⁻¹ ^ length i ≤ 1) :
    entropy q ≤ (∑ i, q i * length i) * log 2 := by
  have e := entropy_le (p:=fun i => (2:ℝ)⁻¹ ^ length i) (L:=0)
    hq norm (fun _ => by positivity) (fun _ _ => by positivity) (by rwa [exp_zero])
  simp only [log_pow,log_inv,mul_neg,←mul_assoc,sum_neg_distrib,←sum_mul] at e
  linarith

def bit (g r : ℝ) (b : Bool) := if b then g*(1-r) else 1-g+g*r
def prob (g r : ι → ℝ) (σ : ι → Bool) := ∏ i, bit (g i) (r i) (σ i)

theorem single (g r : ℝ) : ∑ b, bit g r b = 1 := by
  simp [bit]
  ring

theorem normalize (g r : ι → ℝ) : ∑ σ, prob g r σ = 1 := by
  unfold prob
  rw [←Fintype.prod_sum (κ:=fun _ => Bool) (fun i => bit (g i) (r i))]
  simp only [single,prod_const_one]

theorem nn {g r : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (b : Bool) : 0 ≤ bit g r b := by
  cases b
  · exact add_nonneg (sub_nonneg.mpr hg.2) (mul_nonneg hg.1 hr.1)
  · exact mul_nonneg hg.1 (sub_nonneg.mpr hr.2)

theorem forced {g r ψ : ι → ℝ} {q : (ι → Bool) → ℝ}
    (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ σ, 0 ≤ q σ) (norm : ∑ σ, q σ = 1)
    (ac : ∀ σ, 0 < q σ → 0 < prob g r σ)
    (F : Finset ι) (plateau : ∀ i ∈ F, g i = 1 ∧ r i = exp (-(ψ i)))
    (fixed : ∀ σ, 0 < q σ → ∀ i ∈ F, σ i = false) :
    entropy q + ∑ σ, q σ * log (prob g r σ) ≤ -∑ i ∈ F, ψ i := by
  let f := fun i (b : Bool) => if i ∈ F ∧ b = true then 0 else bit (g i) (r i) b
  let p := fun σ : ι → Bool => ∏ i, f i (σ i)
  have agree (σ) (e : 0 < q σ) : p σ = prob g r σ := by
    apply Fintype.prod_congr
    intro i
    exact ite_eq_right (by rintro ⟨h,t⟩; simp [fixed σ e i h] at t)
  have step (i : ι) : ∑ b, f i b = if i ∈ F then exp (-(ψ i)) else 1 := by
    by_cases h : i ∈ F
    · simp [f,h,bit,(plateau i h).1,(plateau i h).2]
    · simpa [f,h] using single (g i) (r i)
  have mass : ∑ σ, p σ = exp (-∑ i ∈ F, ψ i) := by
    unfold p
    rw [←Fintype.prod_sum f,←sum_neg_distrib,exp_sum]
    simp_rw [step]
    rw [←prod_filter]
    simp
  have h := entropy_le hq norm (p:=p) (fun σ => prod_nonneg fun i _ => by
    unfold f
    split
    · exact le_rfl
    · exact nn (hg i) (hr i) _) (fun σ e => (agree σ e).symm ▸ ac σ e) mass.le
  rw [show (∑ σ, q σ * log (prob g r σ)) = ∑ σ, q σ * log (p σ) by
    apply sum_congr rfl
    intro σ _
    rcases (hq σ).eq_or_lt with e|e
    · rw [←e,zero_mul,zero_mul]
    · rw [agree σ e]]
  exact h

end SunHu.Bits

