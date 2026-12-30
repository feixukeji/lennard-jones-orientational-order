import Orient.Swap.Loc.Survival

/-! Lemma 6.1: pay for an entire family of perturbations, including the
cost of their zero-bit probability and the factorial in the reference mass. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud}

def Prior (r : Run) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  ∀ i < j, r.exitRate i p (ν.2.1 ∪ A) - r.exitRate i p ν.2.1 ≤ (r.a.R j:ℝ)^5

lemma chem_lower (s : RefillScale a) (n : Numeric a)
    (hd : Disjoint ν.2.1 A) (cnt : A.card ≤ (a.R j)^3)
    (h : Prior (run a U) j p ν A) :
    -2*(a.R j:ℝ)^6 ≤ (run a U).chem j p (ν.2.1 ∪ A) - (run a U).chem j p ν.2.1 := by
  let R := (a.R j:ℝ)
  have hr := s.one n j
  have cnt' : (A.card:ℝ) ≤ R^3 := by unfold R; exact_mod_cast cnt
  have β : 0 ≤ a.β := by linarith [s.large]
  have main : -(R^6) ≤ a.β*a.μ*A.card := by
    refine neg_le.mpr ?_
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg β,Nat.abs_cast]
    have l : a.β ≤ R := radius_ge n j
    exact (mul_le_mul (mul_le_mul l (s.chem.trans l) (abs_nonneg _) (by unfold R; positivity))
      cnt' (by positivity) (by unfold R; positivity)).trans
        (by rw [← pow_two,← pow_add]; exact pow_le_pow_right₀ hr (by decide))
  have ji : (j:ℝ) ≤ R := Nat.cast_le.mpr
    ((Nat.le_succ j).trans ((n.step j).trans (bit_count hr).2))
  let f := (run a U).exitRate
  have rate : (∑ i ∈ Finset.range j, (f i p (ν.2.1 ∪ A)-f i p ν.2.1)) ≤ R^6 := by
    refine (Finset.sum_le_sum (g := fun _ => R^5) fun i hi => h i (Finset.mem_range.mp hi)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ' R 5]
    exact mul_le_mul_of_nonneg_right ji (by unfold R; positivity)
  rw [Finset.sum_sub_distrib] at rate
  change -2*R^6 ≤ a.β*a.μ*↑(ν.2.1 ∪ A).card - (∑ i ∈ Finset.range j, f i p (ν.2.1 ∪ A)) -
    (a.β*a.μ*↑ν.2.1.card - ∑ i ∈ Finset.range j, f i p ν.2.1)
  rw [Finset.card_union_of_disjoint hd,Nat.cast_add]
  linarith

def RefillTests (r : Run) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :=
  r.refill j p ν A = 1 ∧ r.crossFactor p ν.2.1 A = 1 ∧
    WallRoom r j p (ν.2.1 ∪ A) (A ∪ r.retained j p ν)

theorem refill_lower (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hi : (run a U).Input j) (old : ∃ B, 0 < (run a U).old j p ν B)
    (tests : RefillTests (run a U) j p ν A) (zero : ∀ x ∈ A, x.2 = ∅)
    (prior : Prior (run a U) j p ν A) :
    let r := run a U
    Real.exp (-(7*(a.R j:ℝ)^13)-r.localH j p ν A) ≤ r.gamma j p ν A := by
  intro r
  have pos : 0 < weight a r.spacing j p ν A false := zero_lt_one.trans_eq tests.1.symm
  obtain ⟨_,good⟩ := completion pos
  have hr := s.one n j
  have cnt := root_count s n v pos
  have chem := chem_lower s n good.2.1 ((Finset.card_le_card Finset.subset_union_left).trans cnt)
    prior
  have loc := local_polynomial (ν := ν) s n v hi good.1 fun _ hx =>
    selected_radius (Nat.cast_pos.mp (zero_lt_one.trans_le hr)) pos (Finset.mem_union_left _ hx)
  have hb : ∀ x ∈ A ∪ retained a j p ν, ∀ k ≤ a.topBit j, k ∉ x.2 := by
    obtain ⟨B,hB⟩ := old
    intro x hx k hk
    rcases Finset.mem_union.mp hx with g|g
    · simp [zero _ g]
    exact retained_zero (l := r.spacing) (A := B) v.2.2.1 hB g hk
  have bits := bits_lower s n cnt hb tests.2.2
  rw [Run.gamma,ite_eq_left ⟨good.1,good.2.1⟩,tests.2.1,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bits (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [chem,(abs_le.mp loc).1,pow_le_pow_right₀ hr (by decide : 6 ≤ 13),
    pow_le_pow_right₀ hr (by decide : 8 ≤ 13)]

end Orient.Swap
