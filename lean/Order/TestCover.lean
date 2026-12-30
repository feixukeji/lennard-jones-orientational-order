import Order.TestLog

/-! The sets used for different outcomes can overlap. Only the sum of
the exponential weights for the available addresses enters the bound. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec

lemma heavy_test {α ι : Type} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    {f : α → ℝ≥0∞} (mf : Measurable f) {a : ℝ}
    (large : ENNReal.ofReal (exp a) < ∫⁻ x, f x ∂μ)
    (S : ι → Set α) (m : ∀ i, MeasurableSet (S i)) (cover : ∀ x, f x ≠ 0 → ∃ i, x ∈ S i)
    (t : ι → ℝ) (small : ∑ i, exp (-t i) ≤ 1) :
    ∃ i, ENNReal.ofReal (exp (a-t i)) < ∫⁻ x in S i, f x ∂μ := by
  by_contra! cheap
  have h (x) : f x ≤ ∑ i, (S i).indicator f x := by
    by_cases hx : f x = 0
    · rw [hx]; exact bot_le
    obtain ⟨i,hi⟩ := cover x hx
    exact le_trans (Set.indicator_of_mem hi f).symm.le
      (single_le_sum (f := fun u => (S u).indicator f x) (fun _ _ => bot_le) (mem_univ i))
  refine large.not_ge ((lintegral_mono h).trans ?_)
  rw [lintegral_finsetSum _ (fun i _ => mf.indicator (m i))]
  have cap (i) : (∫⁻ x, (S i).indicator f x ∂μ) ≤ ENNReal.ofReal (exp (a-t i)) := by
    rw [lintegral_indicator (m i)]
    exact cheap i
  refine (sum_le_sum fun i _ => cap i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  simp only [sub_eq_add_neg,exp_add,← mul_sum]
  exact mul_le_of_le_one_right (exp_pos _).le small

lemma address_sum {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, Fintype (A i)]
    (t : ∀ i, A i → ℝ) (small : ∀ i, ∑ u, exp (-t i u) ≤ 1) :
    ∑ u : ∀ i, A i, exp (-(∑ i, t i (u i))) ≤ 1 := by
  simp_rw [← sum_neg_distrib,exp_sum]
  rw [← Fintype.prod_sum (fun i u => exp (-t i u))]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun i _ => small i)

theorem test_cover : Uniform D fun r B => ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧ ∃ N, Hierarchy p (step r j) (active r j p X) N ∧
    let γ := precision r.a
    let b := B.encode γ j p X
    ∀ (ι : Type) [Fintype ι] (S : ι → Set b.Space), (∀ i, MeasurableSet (S i)) →
    (∀ x ∈ B.piece r γ j p b, ∃ i, x ∈ S i) →
    ∀ t : ι → ℝ, (∑ i, exp (-t i)) ≤ 1 →
    ∃ i Q, OnPiece B r γ j p b Q ∧ (∀ᵐ x ∂Q, x ∈ S i) ∧
      shortfall r B j p X N b (S i) (t i) Q := by
  intro w
  filter_upwards [record_deficit w,test_log w,bigB w] with a deficit bill big
  intro num v cold U hu j inp fail
  obtain ⟨p,X,hx,m,large⟩ := deficit num v cold U hu j inp fail
  obtain ⟨N,net⟩ := hierarchy hx big
  refine ⟨p,X,hx,N,net,?_⟩
  intro γ b ι _ S ms cover t small
  obtain ⟨i,hit⟩ := heavy_test m.ennreal_ofReal large S ms (fun x h =>
    cover x (by
      obtain ⟨σ,mem,_⟩ := exists_ne_zero_of_sum_ne_zero
        (ne_of_gt (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)))
      exact ⟨_,(mem_filter.mp mem).2⟩)) t small
  exact ⟨i,bill num v cold U hu j inp p X hx N net m (S i) (ms i) _ hit⟩

end Orient.Rec
