import Order.ActionEnergySector

/-! Exponentiation and multiplication on the open coloured sectors. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.ActionEnergy
open Concrete SectorSpace

variable {r : Run} {j : ℕ} {p : Period} {A B : ℝ} {u v : Cloud → ℝ}

lemma Estimates.scale_add (hu : Estimates r j p u A) (hv : Estimates r j p v B) (c : ℝ) :
    Estimates r j p (fun X => c * u X + v X) (|c| * A + B) := by
  constructor
  · intro X ok
    refine (abs_add_le _ _).trans (add_le_add ?_ (hv.value X ok))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu.value X ok) (abs_nonneg _)
  intro k x σ hx hσ
  obtain ⟨su,du⟩ := hu.jets k x σ hx hσ
  obtain ⟨sv,dv⟩ := hv.jets k x σ hx hσ
  have sc : ContDiffAt ℝ 7 (c • readSector p σ u) x := su.const_smul c
  refine ⟨sc.add sv,fun n hn => ?_⟩
  have le : (n : WithTop ℕ∞) ≤ 7 := by exact_mod_cast hn
  change ‖iteratedFDeriv ℝ n (c • readSector p σ u + readSector p σ v) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (sc.of_le le) (sv.of_le le),
    iteratedFDeriv_const_smul_apply (su.of_le le)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (dv n hn))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (du n hn) (abs_nonneg _)

lemma Estimates.neg (hu : Estimates r j p u A) :
    Estimates r j p (fun X => -u X) A := by
  refine ⟨fun X ok => by rw [abs_neg]; exact hu.value X ok,?_⟩
  intro k x σ hx hσ
  obtain ⟨sm,d⟩ := hu.jets k x σ hx hσ
  refine ⟨sm.neg,fun n hn => ?_⟩
  change ‖iteratedFDeriv ℝ n (-readSector p σ u) x‖ ≤ A
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact d n hn

private lemma Estimates.on_domain (hu : Estimates r j p u A) {k : ℕ} {σ : Fin k → Bits}
    (hσ : coloured r j σ) : ContDiffOn ℝ 7 (readSector p σ u) (domain r p k) :=
  fun x hx => (hu.jets k x σ hx hσ).1.contDiffWithinAt

def expCost (A : ℝ) := max (Real.exp A) ((Nat.factorial 7 : ℝ) * Real.exp A * (max 1 A)^7)

lemma Estimates.exp (hu : Estimates r j p u A) :
    Estimates r j p (fun X => Real.exp (u X)) (expCost A) := by
  constructor
  · intro X ok
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans (hu.value X ok))).trans (le_max_left _ _)
  intro k x σ hx hσ
  let f := readSector p σ u
  have hs := domain_open r p k
  have hf : ContDiffOn ℝ 7 f (domain r p k) := hu.on_domain hσ
  obtain ⟨sm,d⟩ := hu.jets k x σ hx hσ
  have val : f x ≤ A := (le_abs_self _).trans (hu.value _ (SectorPartials.cloud_valid hx hσ))
  refine ⟨sm.exp,fun n hn => ?_⟩
  have le : (n : WithTop ℕ∞) ≤ 7 := by exact_mod_cast hn
  have one : 1 ≤ max 1 A := le_max_left _ _
  change ‖iteratedFDeriv ℝ n (Real.exp ∘ f) x‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  refine (norm_iteratedFDerivWithin_comp_le (t := univ) (C := Real.exp A) (D := max 1 A)
    Real.contDiff_exp.contDiffOn hf le uniqueDiffOn_univ hs.uniqueDiffOn
    (fun _ _ => mem_univ _) hx ?_ ?_).trans ?_
  · intro i _
    rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr val
  · intro i hi hi'
    rw [iteratedFDerivWithin_of_isOpen i hs hx]
    refine (d i (hi'.trans hn)).trans ((le_max_right 1 A).trans ?_)
    simpa only [pow_one] using pow_le_pow_right₀ one hi
  refine le_trans ?_ (le_max_right _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hn))
    (Real.exp_pos _).le) (pow_le_pow_right₀ one hn) (by positivity) (by positivity)

-- Leibniz gives 2^n terms. The second norm appears once in each term.
lemma Estimates.mul (hu : Estimates r j p u A) (hv : Estimates r j p v B) :
    Estimates r j p (fun X => u X * v X) (2^7 * A * B) := by
  have ha := hu.nonneg
  have hb := hv.nonneg
  constructor
  · intro X ok
    rw [abs_mul]
    exact mul_le_mul ((hu.value X ok).trans (le_mul_of_one_le_left ha (by norm_num)))
      (hv.value X ok) (abs_nonneg _) (by positivity)
  intro k x σ hx hσ
  obtain ⟨su,du⟩ := hu.jets k x σ hx hσ
  obtain ⟨sv,dv⟩ := hv.jets k x σ hx hσ
  have hs := domain_open r p k
  refine ⟨su.mul sv,fun n hn => ?_⟩
  have le : (n : WithTop ℕ∞) ≤ 7 := by exact_mod_cast hn
  have h := norm_iteratedFDerivWithin_mul_le (hu.on_domain hσ) (hv.on_domain hσ)
    hs.uniqueDiffOn hx le
  have eq (g : Sector k → ℝ) (i : ℕ) :
      iteratedFDerivWithin ℝ i g (domain r p k) x = iteratedFDeriv ℝ i g x :=
    iteratedFDerivWithin_of_isOpen i hs hx
  simp_rw [eq] at h
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) ha) hb))
  have e : ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← e,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (du i ((Finset.mem_range_succ_iff.mp hi).trans hn))
    (by positivity)) (dv _ ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) (by positivity)

end Orient.Evo.ActionEnergy
