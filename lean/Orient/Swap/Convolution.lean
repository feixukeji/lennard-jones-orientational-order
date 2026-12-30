import Orient.Swap.Dilation
import Orient.Swap.Step

/-! The normalized product kernel has mass one. This allows the
comparison against a nonzero constant, with no dependence on that
constant in the error bound. -/
noncomputable section
open Set LJ Metric MeasureTheory Orient.Concrete
open scoped Classical
namespace Orient.Swap

lemma kernel_cont (r : ℝ) : Continuous (kernel r) := by
  have c : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  unfold kernel
  rw [step_glue]
  exact c.comp (by fun_prop : Continuous fun x : Plane => 1-‖x‖^2/r^2)

lemma kernel_off {r : ℝ} (hr : 0 < r) {x : Plane} (hx : r < ‖x‖) : kernel r x = 0 := by
  have h : ¬ 0 < 1-‖x‖^2/r^2 := not_lt.mpr <| sub_nonpos.mpr <|
    (one_le_div (by positivity)).mpr (by nlinarith)
  exact ite_eq_right h

lemma kernel_mass {r : ℝ} (hr : 0 < r) : 0 < ∫ x, kernel r x := by
  have hs : HasCompactSupport (kernel r) := by
    refine (isCompact_closedBall (0 : Plane) r).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ isClosed_closedBall)
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun g => hx (kernel_off hr g))
  refine (kernel_cont r).integral_pos_of_hasCompactSupport_nonneg_nonzero hs
    (fun _ => by unfold kernel stepFn; split <;> positivity) (x := 0) ?_
  simp [kernel,stepFn]

lemma kernel_compare {ι : Type} [Fintype ι] {r K c : ℝ} (hr : 0 < r) (hk : 0 ≤ K)
    (f : (ι → Plane) → ℝ)
    (h : ∀ u, (∀ i, ‖u i‖ ≤ r) → ContinuousAt f u ∧ |f u-c| ≤ K) :
    |(∫ u : ι → Plane, (∏ i, kernel r (u i) / (∫ x, kernel r x)) * f u)-c| ≤ K := by
  let q := fun x => kernel r x / (∫ y, kernel r y)
  let d := fun u : ι → Plane => ∏ i, q (u i)
  have q1 : (∫ x, q x) = 1 := by
    unfold q
    rw [integral_div,div_self (kernel_mass hr).ne']
  have d1 : (∫ u, d u) = 1 := by
    unfold d
    rw [integral_fintype_prod_volume_eq_pow,q1,one_pow]
  have di := Integrable.of_integral_ne_zero (ne_of_eq_of_ne d1 one_ne_zero)
  have dc : Continuous d := continuous_finsetProd _ fun i _ =>
    ((kernel_cont r).comp (continuous_apply i)).div_const _
  have mem (u : ι → Plane) : u ∈ closedBall (0 : ι → Plane) r ↔ ∀ i, ‖u i‖ ≤ r := by
    simp [closedBall_pi _ hr.le]
  have fi : Integrable (fun u => d u * f u) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ι → Plane) r)
      (dc.continuousOn.mul (show ContinuousOn f _ from fun x hx =>
        (h x ((mem x).mp hx)).1.continuousWithinAt))).integrable_of_forall_notMem_eq_zero ?_
    intro u hu
    rw [mem] at hu
    push Not at hu
    obtain ⟨i,hi⟩ := hu
    have zero : q (u i) = 0 := by simp [q,kernel_off hr hi]
    change (∏ j, q (u j)) * f u = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) zero,zero_mul]
  have b := kernel_bound hr hk (fun u => f u-c) fun u hu => (h u hu).2
  change |∫ u, d u * (f u - c)| ≤ _ at b
  simp only [mul_sub] at b
  rw [integral_sub fi (di.mul_const c),integral_mul_const,d1,one_mul] at b
  exact b

variable {a : Params} {U : Correction} {b L r : ℝ} {R : ℕ} {C A : Cloud} {z : Plane}

lemma price_mono (hη : 0 < a.η) (hb : 0 ≤ b) (hr : 0 ≤ r)
    {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    price a b x r s ≤ price a b y r s := by
  have := pairLip_pos a.w hη
  have := hx.trans hxy
  unfold price
  gcongr

theorem convolve_error (sm : small a.η L b U) (hη : 0 < a.η) (hb : 0 ≤ b)
    (hR : 0 < R) (hr : 0 ≤ r) (hs : separated none a.η (C ∪ A))
    (near : ∀ i ∈ C ∪ A, ‖i.1-z‖ ≤ r) :
    |convolve a U R z C A - (planeH a U (C ∪ A) - planeH a U C)| ≤
      2 * price a b (C ∪ A).card r (1/(R:ℝ)^6) := by
  let I := C ∪ A
  let t := 1/(R:ℝ)^6
  let Y := dilate z t I
  have tp : 0 ≤ t := by unfold t; positivity
  have := pairLip_pos a.w hη
  refine kernel_compare (r := a.η/(8*(R:ℝ)^6)) (by positivity)
    (by unfold price; positivity) (fun u => planeH a U (Y u I) - planeH a U (Y u C)) ?_
  intro u hu
  have hu' : ∀ i, ‖u i‖ ≤ a.η*t/8 := fun i => (hu i).trans_eq (by unfold t; ring)
  have all := dilution (z := z) sm hη hb tp hs (Finset.Subset.refl I) hu'
  have sub : C ⊆ I := Finset.subset_union_left
  have ext := dilution (z := z) sm hη hb tp hs sub hu'
  refine ⟨all.1.sub ext.1,?_⟩
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (all.2 r hr near)
    ((ext.2 r hr near).trans (price_mono hη hb hr tp (by positivity)
      (Nat.cast_le.mpr (Finset.card_le_card sub)))))

end Orient.Swap
