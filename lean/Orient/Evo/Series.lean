import Orient.Evo.Comparison

/-! Global evolution of a positive bounded time-dependent linear operator.
The series is summed in the space on which the operator acts, so all
derivatives in its norm survive the time integration. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Orient.Evo
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma primitive {f : ℝ → E} (h : ContinuousOn f (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u, f s) (f t) (Icc 0 1) t := by
  have : Fact (t ∈ Icc (0:ℝ) 1) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (h.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht)).intervalIntegrable
    (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h t ht)

def term (B : ℝ → E →L[ℝ] E) (x : E) : ℕ → ℝ → E
  | 0, _ => x
  | n+1, t => ∫ s in (0:ℝ)..t, B s (term B x n s)

variable {B : ℝ → E →L[ℝ] E} {x : E} {K : ℝ}

lemma term_continuous (h : ContinuousOn B (Icc 0 1)) (n : ℕ) :
    ContinuousOn (term B x n) (Icc 0 1) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact fun t ht => (primitive (h.clm_apply ih) ht).continuousWithinAt

omit [CompleteSpace E] in
lemma term_bound (k : 0 ≤ K) (b : ∀ t ∈ Icc (0:ℝ) 1, ‖B t‖ ≤ K)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖term B x n t‖ ≤ ‖x‖ * (K^n / n.factorial) * t^n := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    let C := K * (‖x‖ * (K^n / n.factorial))
    rw [term]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => C * s^n) ht.1
      (Eventually.of_forall fun s hs => ?_) ((by fun_prop : Continuous
        (fun s : ℝ => C*s^n)).intervalIntegrable _ _)).trans_eq ?_
    · have u : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.trans ht.2⟩
      rw [show C * s^n = K * (‖x‖ * (K^n / n.factorial) * s^n) by unfold C; ring]
      exact ((B s).le_opNorm _).trans (mul_le_mul (b s u) (ih u) (norm_nonneg _) k)
    · rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : n+1 ≠ 0),
        sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ K]
      unfold C
      field_simp

omit [CompleteSpace E] in
private lemma exchange {f : ℕ → ℝ → E} {a : ℕ → ℝ}
    (c : ∀ n, ContinuousOn (f n) (Icc 0 1)) (s : Summable a)
    (b : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, ‖f n t‖ ≤ a n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∑' n, ∫ u in (0:ℝ)..t, f n u) = ∫ u in (0:ℝ)..t, ∑' n, f n u := by
  simp only [intervalIntegral.integral_of_le ht.1]
  have sub := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht
  apply integral_tsum_of_summable_integral_norm
  · exact fun n => ((c n).mono sub).intervalIntegrable.1
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => ?_) (s.mul_right |t-0|)
  rw [← intervalIntegral.integral_of_le ht.1]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact b n u (sub (uIoc_subset_uIcc hu))

/-- The positive time-ordered series. Positivity is tested simultaneously
by any family of continuous linear evaluation functionals. -/
theorem positive_evolution {ι : Type*} (ev : ι → E →L[ℝ] ℝ)
    (one : ∀ i, ev i x = 1) (c : ContinuousOn B (Icc 0 1))
    (pos : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, (∀ i, 0 ≤ ev i y) → ∀ i, 0 ≤ ev i (B t y)) :
    ∃ u : ℝ → E, u 0 = x ∧ ContinuousOn u (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, (∀ i, 1 ≤ ev i (u t)) ∧
        HasDerivWithinAt u (B t (u t)) (Icc 0 1) t := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  have k := (norm_nonneg _).trans (b 0 (left_mem_Icc.mpr zero_le_one))
  let a := fun n : ℕ => ‖x‖ * (K^n / n.factorial)
  let u := fun t => ∑' n, term B x n t
  have sa : Summable a := (Real.summable_pow_div_factorial K).mul_left _
  have w (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖term B x n t‖ ≤ a n := by
    exact (term_bound k b n ht).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ ht.1 ht.2))
  have sm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Summable (fun n => term B x n t) :=
    .of_norm_bounded sa (fun n => w n t ht)
  have cont : ContinuousOn u (Icc 0 1) := continuousOn_tsum (term_continuous c) sa w
  have e (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      u t = x + ∫ v in (0:ℝ)..t, B v (u v) := by
    rw [show u t = _ from (sm t ht).tsum_eq_zero_add]
    simp only [term]
    congr 1
    rw [exchange (fun n => c.clm_apply (term_continuous (x := x) c n)) (sa.mul_left K)
      (fun n v hv => ((B v).le_opNorm _).trans (mul_le_mul (b v hv) (w n v hv) (norm_nonneg _) k)) ht]
    apply intervalIntegral.integral_congr
    exact fun v hv => ((B v).map_tsum (sm v
      (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht hv))).symm
  have z : u 0 = x := by rw [e 0 (left_mem_Icc.mpr zero_le_one),intervalIntegral.integral_same,add_zero]
  have ne (n) (t) (ht : t ∈ Icc (0:ℝ) 1) (i) : 0 ≤ ev i (term B x n t) := by
    induction n generalizing t i with
    | zero => rw [term,one]; exact zero_le_one
    | succ n ih =>
      have ch := c.clm_apply (term_continuous (x := x) c n)
      rw [term,← (ev i).intervalIntegral_comp_comm
        (ch.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht)).intervalIntegrable]
      apply intervalIntegral.integral_nonneg ht.1
      intro v hv
      have mem : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans ht.2⟩
      exact pos v mem _ (ih v mem) i
  refine ⟨u,z,cont,fun t ht => ⟨?_,?_⟩⟩
  · intro i
    rw [show u t = _ from (sm t ht).tsum_eq_zero_add,map_add,term,one,
      (ev i).map_tsum ((summable_nat_add_iff 1).mpr (sm t ht))]
    exact le_add_of_nonneg_right (tsum_nonneg fun n => ne _ _ ht _)
  · exact ((primitive (c.clm_apply cont) ht).const_add x).congr
      (fun v hv => e v hv) (e t ht)

end Orient.Evo
