import Orient.Statement
import LJExp.Trans

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient

lemma ext_le (i) : extField i ≤ (inferInstance : MeasurableSpace Config) :=
  measurable_iff_comap_le.mp (Config.measurable_out measurableSet_closedBall)
lemma tail_le : tail ≤ (inferInstance : MeasurableSpace Config) := iInf_le_of_le 0 (ext_le 0)

lemma ext_anti : Antitone extField := by
  intro i j hij A hA
  obtain ⟨B,hB,rfl⟩ := hA
  refine ⟨_, Config.measurable_out (measurableSet_closedBall (x := (0 : Plane))
    (ε := (j : ℝ))) hB, ?_⟩
  have sub : Metric.closedBall (0 : Plane) (i : ℝ) ⊆ Metric.closedBall 0 (j : ℝ) :=
    Metric.closedBall_subset_closedBall (by exact_mod_cast hij)
  ext S
  simp only [mem_preimage]
  have he : (S.out (Metric.closedBall 0 (i : ℝ))).out (Metric.closedBall 0 (j : ℝ)) =
      S.out (Metric.closedBall 0 (j : ℝ)) := by
    apply Config.ext'
    ext a
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun ha => h.2 (sub ha)⟩,h.2⟩⟩
  rw [he]

variable {m n β μ : ℝ} {P : Measure Config} {A : Set Config}

lemma tail_update (ha : MeasurableSet[tail] A) (z : Plane) (r : ℝ)
    (S : Config) {k : ℕ} (x : Fin k → Plane) (hx : ∀ i, x i ∈ Local.square z r) :
    (S.out (Local.square z r)).add x ∈ A ↔ S ∈ A := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2*r + ‖z‖)
  obtain ⟨B,_,rfl⟩ := (MeasurableSpace.measurableSet_iInf.mp ha j)
  have sub : Local.square z r ⊆ Metric.closedBall 0 (j : ℝ) := by
    intro y hy
    have ht := Metric.mem_closedBall.mp (square_subset_ball z r hy)
    rw [dist_eq_norm] at ht
    exact mem_closedBall_zero_iff.mpr (by linarith [norm_le_norm_sub_add y z])
  have he : ((S.out (Local.square z r)).add x).out (Metric.closedBall 0 (j : ℝ)) =
      S.out (Metric.closedBall 0 (j : ℝ)) := by
    apply Config.ext'
    change (range x ∪ (S.val \ Local.square z r)) \ _ = S.val \ _
    ext a
    constructor
    · rintro ⟨(⟨i,rfl⟩ | h), hn⟩
      · exact (hn (sub (hx i))).elim
      · exact ⟨h.1, hn⟩
    · rintro ⟨h, hn⟩
      exact ⟨Or.inr ⟨h, fun h' => hn (sub h')⟩, hn⟩
  simp only [mem_preimage, he]

lemma tail_gibbs (hP : Exp.IsGibbs m n β μ P) (ha : MeasurableSet[tail] A)
    (hp : P A ≠ 0) : Exp.IsGibbs m n β μ (cond P A) := by
  classical
  have := hP.prob
  have hA := tail_le _ ha
  refine ⟨cond_isProbabilityMeasure hp, fun z s hs =>
    cond_absolutelyContinuous.ae_le (hP.fin z s hs), ?_⟩
  intro z s hs f hf
  rw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_smul_measure,
    ← lintegral_indicator hA, ← lintegral_indicator hA, hP.dlr z s hs _ (hf.indicator hA)]
  congr 1
  refine lintegral_congr fun S => ?_
  let Λ := Local.square z s
  let W := fun k (x : Fin k → Plane) => Exp.gWeight m n β μ (S.out Λ) x
  let F := fun k (x : Fin k → Plane) => W k x * A.indicator f ((S.out Λ).add x)
  let G' := fun k (x : Fin k → Plane) => W k x * (if S ∈ A then f ((S.out Λ).add x) else 0)
  have eq (k) (x : Fin k → Plane) (hx : ∀ i, x i ∈ Λ) : F k x = G' k x := by
    simp only [F, G', Λ, indicator, tail_update ha z s S x hx]
  have hfg : poissonInt Λ F = poissonInt Λ G' :=
    le_antisymm (poissonInt_mono_ae (measurableSet_square _ _) fun k =>
      Eventually.of_forall fun x hx => (eq k x hx).le)
      (poissonInt_mono_ae (measurableSet_square _ _) fun k =>
      Eventually.of_forall fun x hx => (eq k x hx).ge)
  change _ * poissonInt Λ F = _
  rw [hfg]
  by_cases h : S ∈ A
  · rw [indicator_of_mem h]
    simp only [G', ite_eq_left h]
    rfl
  · rw [indicator_of_notMem h]
    simp [G', h, poissonInt]

lemma tail_stationary (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : Exp.IsGibbs m n β μ P) (ha : MeasurableSet[tail] A) (hp : P A ≠ 0) :
    Stationary (cond P A) :=
  gibbsStationary _ _ _ _ hn hm hb _ (tail_gibbs hP ha hp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma tr_integral (hp : Stationary P) (f : Config → E) (y : Plane) :
    (∫ S, tr f y S ∂P) = ∫ S, f S ∂P := by
  change (∫ S, f (shiftEquiv (-y) S) ∂P) = _
  rw [← (shiftEquiv (-y)).measurableEmbedding.integral_map f]
  exact congrArg (fun Q => ∫ S, f S ∂Q) (hp.shift _)

lemma tail_tr (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P)
    {f : Config → E} (hf : Integrable f P) (y : Plane) :
    P[tr f y | tail] =ᵐ[P] P[f | tail] := by
  have := hP.prob
  have hp := gibbsStationary _ _ _ _ hn hm hb _ hP
  have hi : Integrable (tr f y) P := MeasurePreserving.integrable_comp_of_integrable
    (show MeasurePreserving (Config.shift (-y)) P P from ⟨Config.measurable_shift' _, hp.shift _⟩) hf
  refine ae_eq_condExp_of_forall_setIntegral_eq tail_le hf
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro A ha _
  rw [setIntegral_condExp tail_le hi ha]
  by_cases hz : P A = 0
  · simp [Measure.restrict_eq_zero.mpr hz]
  have h := tr_integral (tail_stationary hn hm hb hP ha hz) f y
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure] at h
  have h0 : ((P A)⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hz,measure_ne_top P A⟩)
  simpa only [smul_smul, inv_mul_cancel₀ h0, one_smul] using
    congrArg (fun v => (((P A)⁻¹).toReal)⁻¹ • v) h

lemma tail_condExp (ha : MeasurableSet[tail] A) (hp : P A ≠ 0) [IsProbabilityMeasure P]
    {f : Config → E} (hf : Integrable f P) :
    (cond P A)[f | tail] =ᵐ[cond P A] P[f | tail] := by
  have := cond_isProbabilityMeasure hp
  have hi {g : Config → E} (hg : Integrable g P) : Integrable g (cond P A) :=
    hg.restrict.smul_measure (ENNReal.inv_ne_top.mpr hp)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq tail_le (hi hf)
    (fun _ _ _ => (hi integrable_condExp).integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro B hB _
  rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (tail_le _ hB),
    integral_smul_measure, integral_smul_measure, setIntegral_condExp tail_le hf (hB.inter ha)]

end Orient
