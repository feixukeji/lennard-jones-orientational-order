import Order.GraphMoments

/-! A finite maximum of centred linear observables. Splitting at
four times the logarithm of the cardinality in exponential coordinates
keeps the moment constant independent of the number of observables. -/
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace Orient.Vib
open Cpl

namespace MaxLinear

def cost (n : ℕ) : ℝ := 4^n * (1+2*n.factorial)

lemma cost_pos (n : ℕ) : 0 < cost n := by unfold cost; positivity

lemma scalar (n : ℕ) {L t : ℝ} (hL : 1 ≤ L) (ht : 0 < t) (x : ℝ) :
    |x|^n ≤ (4*L/t)^n *
      (1+(n.factorial:ℝ)*exp (-(2*L))*(exp (t*x)+exp (-t*x))) := by
  have pos := zero_lt_one.trans_le hL
  rcases le_or_gt |x| (4*L/t) with small|big
  · exact (pow_le_pow_left₀ (abs_nonneg _) small n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  let a := t*|x|/2
  have ep : 0 ≤ a := by unfold a; positivity
  have tail : exp a ≤ exp (-(2*L))*(exp (t*x)+exp (-t*x)) := by
    have e : exp (t*|x|) ≤ exp (t*x)+exp (-t*x) := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      rw [abs_of_nonpos h,mul_neg,neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    unfold a
    linarith only [(div_lt_iff₀ ht).mp big]
  have pay : a^n ≤ (n.factorial:ℝ)*exp (-(2*L))*(exp (t*x)+exp (-t*x)) := by
    have h := (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp a ep n)
    rw [mul_comm] at h
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have absorb : |x| ≤ (4*L/t)*a := by
    rw [show 4*L/t*a = 2*L*|x| by unfold a; field_simp; ring]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hL])
  refine (pow_le_pow_left₀ (abs_nonneg _) absorb n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pay.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

variable {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)} {B L : ℝ}

lemma mgf_budget (hk : SmoothEnergy K) (hp : Boltzmann K P) (A : Vec d →L[ℝ] ℝ)
    (hb : 0 < B) (hL : 0 < L) (dual : ∀ x v, (A v)^2 ≤ B*Mod.D₂ K x v v)
    (mean : (∫ z, A z ∂P) = 0) :
    let t := √(L/B)
    Budget P (fun z => exp (t*A z)+exp (-t*A z)) (2*exp L) := by
  intro t
  have mg := linear_concentration brascampLieb hk hp A hb.le dual mean
  have single (s : ℝ) (hs : s^2 = L/B) :
      Budget P (fun z => exp (s*A z)) (exp L) := by
    refine ⟨mg.integrable_exp_mul s, (mg.mgf_le s).trans ?_⟩
    change exp (B*s^2/2) ≤ _
    rw [exp_le_exp,hs,mul_div_cancel₀ _ hb.ne']
    linarith only [hL]
  have ht : t^2 = L/B := sq_sqrt (by positivity)
  rw [two_mul]
  exact (single t ht).add (single (-t) ((neg_sq _).trans ht))

theorem maximum {ι : Type} (S : Finset ι) (A : ι → Vec d →L[ℝ] ℝ) (n : ℕ)
    (hk : SmoothEnergy K) (hp : Boltzmann K P) (hb : 0 < B) (hL : 1 ≤ L)
    (size : (S.card:ℝ) ≤ exp L)
    (dual : ∀ i ∈ S, ∀ x v, (A i v)^2 ≤ B*Mod.D₂ K x v v)
    (mean : ∀ i ∈ S, (∫ z, A i z ∂P) = 0) :
    ∃ g, Budget P g (cost n * (√(L*B))^n) ∧
      ∀ z, 0 < g z ∧ ∀ i ∈ S, |A i z|^n ≤ g z := by
  have := hp.1
  have pos := zero_lt_one.trans_le hL
  let t := √(L/B)
  have ht : 0 < t := by unfold t; positivity
  let F (i : ι) (z : Vec d) := exp (t*A i z)+exp (-t*A i z)
  let c := (n.factorial:ℝ)*exp (-(2*L))
  have cp : 0 < c := by unfold c; positivity
  have bound : Budget P (fun z => ∑ i ∈ S, F i z) (2*exp (2*L)) := by
    have f (i) (hi : i ∈ S) : Budget P (F i) (2*exp L) :=
      mgf_budget hk hp (A i) hb pos (dual i hi) (mean i hi)
    refine (Budget.sum f).mono ?_
    rw [sum_const,nsmul_eq_mul,two_mul L,exp_add]
    exact (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ 2*exp L)).trans_eq (by ring)
  have one : Budget P (fun _ => 1) 1 := ⟨integrable_const _,by simp⟩
  have main := (one.add (bound.mul cp.le)).mul (by positivity : 0 ≤ (4*L/t)^n)
  refine ⟨_,main.mono ?_,fun z => ?_⟩
  · have e : 4*L/t = 4*√(L*B) := by
      rw [div_eq_iff ht.ne',mul_assoc,show t = √(L/B) from rfl,← sqrt_mul (by positivity),
        show L*B*(L/B) = L^2 by field_simp,sqrt_sq pos.le]
    have a : c*(2*exp (2*L)) = 2*n.factorial := by
      unfold c
      rw [exp_neg]
      field_simp
    rw [a,e,mul_pow,cost]
    exact le_of_eq (by ring)
  have fn (i) (_ : i ∈ S) : 0 ≤ F i z := by unfold F; positivity
  have nn := sum_nonneg fn
  refine ⟨by positivity,fun i hi => ?_⟩
  exact (scalar n hL ht (A i z)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (single_le_sum fn hi) cp.le)) (by positivity))

end MaxLinear
end Orient.Vib
