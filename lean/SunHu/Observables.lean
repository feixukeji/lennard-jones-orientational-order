import SunHu.Passage

/-! Passage of the unbounded marked statistic to the limiting law. -/
open LJ LJ.Local MeasureTheory Filter Topology Finset
noncomputable section
namespace SunHu.Spec

variable {Q : ℕ → Measure Config} {P : Measure Config} {f : Config → ℝ}

theorem defect_local {l : ℝ} (hl : 0 < l) (q : ℝ) (s : ℕ) :
    Depends (defect l q s) := by
  obtain ⟨_,_,e⟩ := transfer_edits
  refine ⟨2*(s:ℝ)+1.3*l,?_⟩
  intro X Y h
  have a := e l q hl s X Y ∅ (fun x m _ => h x m)
  have b := e l q hl s Y X ∅ (fun x m _ => (h x m).symm)
  exact le_antisymm (by simpa using a) (by simpa using b)

theorem uniform_dominated (m : Uniform Q (fun X => N X^2)) (st : ∀ j, Stationary (Q j))
    {C : ℝ} {s : ℕ} (mf : Measurable f) (nn : ∀ X, 0 ≤ f X)
    (bd : ∀ X, f X ≤ C*Count s X) :
    Uniform Q (fun X => f X^2) := by
  obtain ⟨K,e⟩ := m
  let B := SunHu.bins s
  let y := fun z : ℕ × ℕ => -grid z.1 z.2
  let V (z : ℕ × ℕ) (X : Config) := N (X.shift (y z))
  let H X := ∑ z ∈ B, (V z X)^2
  let M := C^2*(B.card:ℝ)
  have p : 0 ≤ M := by unfold M; positivity
  have dom (X : Config) : f X ^ 2 ≤ M*H X := by
    have c : Count s X = ∑ z ∈ B, V z X := by
      rw [count_as_sum]; unfold B SunHu.bins; rw [sum_product]
    have a := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun z => V z X)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
    apply (pow_le_pow_left₀ (nn X) (bd X) 2).trans
    rw [mul_pow,c]
    unfold M H
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a (sq_nonneg _)
  refine ⟨M*(B.card*K),?_⟩
  intro j
  have mp (z) : MeasurePreserving (Config.shift (y z)) (Q j) (Q j) :=
    ⟨Config.measurable_shift' _,(st j).shift _⟩
  have i (z) (_ : z ∈ B) : Integrable (fun X => (V z X)^2) (Q j) :=
    (mp z).integrable_comp_of_integrable (e j).1
  have k : Integrable (fun X => M*H X) (Q j) := (integrable_finsetSum _ i).const_mul M
  have t : Integrable (fun X => f X^2) (Q j) := k.mono'
    (mf.pow_const _).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact dom X)
  refine ⟨t,(integral_mono t k dom).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ p
  unfold H
  rw [integral_finsetSum _ i]
  have g (z) (_ : z ∈ B) : (∫ X, (V z X)^2 ∂Q j) ≤ K := by
    have a := integral_map (μ:=Q j) (mp z).measurable.aemeasurable
      (meas_N.pow_const (2:ℕ)).aestronglyMeasurable
    rw [(mp z).map_eq] at a
    exact a.ge.trans (e j).2
  simpa using sum_le_sum g

theorem LocalLimit.defect_mean [IsProbabilityMeasure P] (l : LocalLimit Q P)
    (m : Uniform Q (fun X => N X^2)) (st : ∀ j, Stationary (Q j))
    {r : ℝ} (hr : 0 < r) (q : ℝ) (s : ℕ) :
    Tendsto (fun j => ∫ X, defect r q s X ∂Q j) atTop
      (𝓝 (∫ X, defect r q s X ∂P)) := by
  let : ∀ j, IsFiniteMeasure (Q j) := fun j => by let := (st j).prob; infer_instance
  apply l.mean (defect_meas _ _ _) (defect_nonneg _ _ _) (defect_local hr _ _)
  exact uniform_dominated m st (s:=s) (C:=1) (defect_meas _ _ _) (defect_nonneg _ _ _)
    (fun X => by rw [one_mul,defect]; exact sub_le_self _ (norm_nonneg _))

end SunHu.Spec

