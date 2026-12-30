import LJLocal.StatementGibbs
import LJLocal.PointExcess

/-!
# Gibbs states: splitting of configurations and the basic inequality

`dlr_le` and `mean_le` replace the entropy argument of the paper: a function `f = e^G` with
`f(X ∪ ξ) e^{-βH(X|ξ)} ≤ (Z(ξ)/K) e^{F(X)}`, where `E_π e^F ≤ K`, has expectation at most `1`
under a Gibbs state, and `1 + G ≤ e^G`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace LJ.Local

open LJ

/-! ### Squares -/

lemma continuous_coord (i : Fin 2) : Continuous fun x : Plane => x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

lemma measurable_coord (i : Fin 2) : Measurable fun x : Plane => x i := (continuous_coord i).measurable

lemma square_eq (z : Plane) (s : ℝ) :
    square z s = (fun x : Plane => (x : Fin 2 → ℝ)) ⁻¹' univ.pi fun i => Ico (z i) (z i + s) := by
  ext x; simp [square]

lemma measurableSet_square (z : Plane) (s : ℝ) : MeasurableSet (square z s) := by
  have h : square z s = ⋂ i : Fin 2, {x : Plane | z i ≤ x i ∧ x i < z i + s} := by
    ext x; simp [square]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const (measurable_coord i)).inter
    (measurableSet_lt (measurable_coord i) measurable_const)

lemma volume_square (z : Plane) {s : ℝ} (hs : 0 ≤ s) :
    volume (square z s) = ENNReal.ofReal (s ^ 2) := by
  rw [square_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico, ← ENNReal.ofReal_mul hs, pow_two]

lemma norm_le_of_coord {v : Plane} {c : ℝ} (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp ?_
  rw [norm_sq_coord]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  rw [sq_abs] at h0 h1
  nlinarith

lemma abs_coord_le (v : Plane) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [sq_abs, norm_sq_coord]
  fin_cases i
  · change v 0 ^ 2 ≤ _; nlinarith [sq_nonneg (v 1)]
  · change v 1 ^ 2 ≤ _; nlinarith [sq_nonneg (v 0)]

lemma square_subset_ball (z : Plane) (s : ℝ) : square z s ⊆ Metric.closedBall z (2 * s) := by
  intro x hx
  rw [mem_closedBall_iff_norm]
  refine norm_le_of_coord fun i => ?_
  have h := hx i
  have e : (x - z) i = x i - z i := rfl
  rw [e, abs_le]; constructor <;> linarith [h.1, h.2]

lemma square_subset_ball_zero (s : ℝ) : square 0 s ⊆ Metric.closedBall 0 (2 * s) :=
  square_subset_ball 0 s

namespace Config

variable (S : Config) {Λ : Set Plane}

lemma meas_out (hΛ : MeasurableSet Λ) : (S.out Λ).meas = S.meas.restrict Λᶜ := by
  rw [meas, meas, Measure.restrict_restrict hΛ.compl, inter_comm]
  rfl

lemma measurable_out (hΛ : MeasurableSet Λ) : Measurable fun S : Config => S.out Λ := by
  refine measurable_of_meas fun B hB => ?_
  simp only [meas_out _ hΛ, Measure.restrict_apply hB]
  exact measurable_meas_set measurable_id (measurable_snd (hB.inter hΛ.compl))

/-- The part of the configuration in `Λ`. -/
def inn (Λ : Set Plane) : Config := S.out Λᶜ

lemma inn_carrier : (S.inn Λ).1 = S.1 ∩ Λ := by
  change S.1 \ Λᶜ = _
  rw [diff_compl]

lemma meas_inn (hΛ : MeasurableSet Λ) : (S.inn Λ).meas = S.meas.restrict Λ := by
  rw [inn, meas_out _ hΛ.compl, compl_compl]

lemma measurable_inn (hΛ : MeasurableSet Λ) : Measurable fun S : Config => S.inn Λ :=
  measurable_out hΛ.compl

lemma lintegral_split (hΛ : MeasurableSet Λ) (f : Plane → ℝ≥0∞) :
    ∫⁻ x, f x ∂S.meas = ∫⁻ x in Λ, f x ∂S.meas + ∫⁻ x, f x ∂(S.out Λ).meas := by
  rw [meas_out _ hΛ, lintegral_add_compl f hΛ]

section add

variable {S} {n : ℕ} {x : Fin n → Plane}

lemma out_add (hx : ∀ i, x i ∈ Λ) : ((S.out Λ).add x).out Λ = S.out Λ := by
  apply ext'
  change (range x ∪ S.1 \ Λ) \ Λ = S.1 \ Λ
  ext y
  constructor
  · rintro ⟨⟨i, rfl⟩ | h, h2⟩
    · exact absurd (hx i) h2
    · exact h
  · exact fun h => ⟨Or.inr h, h.2⟩

lemma inn_add (hx : ∀ i, x i ∈ Λ) : (((S.out Λ).add x).inn Λ).1 = range x := by
  rw [inn_carrier]
  change (range x ∪ S.1 \ Λ) ∩ Λ = range x
  ext y
  constructor
  · rintro ⟨h | h, h2⟩
    · exact h
    · exact absurd h2 h.2
  · rintro ⟨i, rfl⟩; exact ⟨Or.inl ⟨i, rfl⟩, hx i⟩

/-- An enumeration of the points of a finite configuration agrees with a given one up to the
order. -/
lemma exists_equiv {T : Config} (hxi : Function.Injective x) (hT : T.1 = range x) {M : ℝ}
    (hM : ∀ i, ‖x i‖ ≤ M) : ∃ σ : Fin (T.trace M).card ≃ Fin n, ∀ i, T.pts M i = x (σ i) := by
  have hmem : ∀ i, x i ∈ T.trace M := fun i => T.mem_trace.mpr ⟨hT ▸ ⟨i, rfl⟩, hM i⟩
  have hb : Function.Bijective fun i => (⟨x i, hmem i⟩ : T.trace M) := by
    refine ⟨fun i j e => hxi (Subtype.mk.inj e), ?_⟩
    rintro ⟨y, hy⟩
    have h1 := (T.mem_trace.mp hy).1
    rw [hT] at h1
    obtain ⟨i, rfl⟩ := h1
    exact ⟨i, rfl⟩
  refine ⟨(T.trace M).equivFin.symm.trans (Equiv.ofBijective _ hb).symm, fun i => ?_⟩
  have h := (Equiv.ofBijective _ hb).apply_symm_apply ((T.trace M).equivFin.symm i)
  exact (congrArg Subtype.val h).symm

lemma lintegral_of_range {T : Config} (hxi : Function.Injective x) (hT : T.1 = range x)
    (f : Plane → ℝ≥0∞) : ∫⁻ y, f y ∂T.meas = ∑ i, f (x i) := by
  obtain ⟨M, hM⟩ := (finite_range x).isBounded.exists_norm_le
  have hM' : ∀ i, ‖x i‖ ≤ M := fun i => hM _ ⟨i, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_equiv hxi hT hM'
  have h1 : T.meas = T.meas.restrict (Metric.closedBall 0 M) := by
    rw [meas, Measure.restrict_restrict measurableSet_closedBall]
    congr 1
    rw [eq_comm, inter_eq_right, hT]
    rintro _ ⟨i, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hM' i)
  rw [h1, setLIntegral_ball, ← sum_pts, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ => by rw [hσ]

end add

end Config

/-! ### The basic inequality -/

variable {P : Measure Config} {β μ : ℝ}

lemma poissonInt_mono_ae {Λ : Set Plane} (hΛ : MeasurableSet Λ)
    {f g : ∀ n : ℕ, (Fin n → Plane) → ℝ≥0∞}
    (h : ∀ n, ∀ᵐ x : Fin n → Plane, (∀ i, x i ∈ Λ) → f n x ≤ g n x) :
    poissonInt Λ f ≤ poissonInt Λ g := by
  unfold poissonInt
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun n => mul_le_mul_right ?_ _) _
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => hΛ)]
  filter_upwards [h n] with x hx hm
  exact hx fun i => hm i (mem_univ i)

lemma poissonInt_const_mul {Λ : Set Plane} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : ∀ n : ℕ, (Fin n → Plane) → ℝ≥0∞) :
    poissonInt Λ (fun n x => c * f n x) = c * poissonInt Λ f := by
  unfold poissonInt
  simp only [lintegral_const_mul' _ _ hc]
  have e : ∀ n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      (c * ∫⁻ x in Set.univ.pi (fun _ : Fin n => Λ), f n x) =
      c * ((n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x in Set.univ.pi (fun _ : Fin n => Λ), f n x) :=
    fun n => mul_left_comm _ _ _
  simp only [e]
  rw [ENNReal.tsum_mul_left, mul_left_comm]

/-- The expectation of a function which is dominated in the sense of the DLR equations. -/
theorem dlr_le (hP : IsGibbs β μ P) {z : Plane} {s : ℝ} (hs : 0 < s) {f : Config → ℝ≥0∞}
    (hf : Measurable f) {K : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤)
    {F : ∀ n : ℕ, (Fin n → Plane) → ℝ≥0∞} (hF : poissonInt (square z s) F ≤ K)
    (h : ∀ᵐ S ∂P, partG β μ (square z s) (S.out (square z s)) ≠ ⊤ →
      ∀ n, ∀ᵐ x : Fin n → Plane, (∀ i, x i ∈ square z s) →
        K * (gWeight β μ (S.out (square z s)) x * f ((S.out (square z s)).add x)) ≤
          partG β μ (square z s) (S.out (square z s)) * F n x) :
    ∫⁻ S, f S ∂P ≤ 1 := by
  haveI := hP.prob
  rw [hP.dlr z s hs f hf]
  have key : ∀ᵐ S ∂P, (partG β μ (square z s) (S.out (square z s)))⁻¹ *
      poissonInt (square z s) (fun _ x =>
        gWeight β μ (S.out (square z s)) x * f ((S.out (square z s)).add x)) ≤ 1 := by
    filter_upwards [h] with S hS
    set Z := partG β μ (square z s) (S.out (square z s)) with hZ
    set J := poissonInt (square z s) (fun _ x =>
        gWeight β μ (S.out (square z s)) x * f ((S.out (square z s)).add x)) with hJ
    by_cases hZt : Z = ⊤
    · rw [hZt, ENNReal.inv_top, zero_mul]; exact zero_le
    have h1 : K * J ≤ Z * K := by
      rw [hJ, ← poissonInt_const_mul hKt]
      refine (poissonInt_mono_ae (measurableSet_square z s) (hS hZt)).trans ?_
      rw [poissonInt_const_mul hZt]
      exact mul_le_mul_right hF _
    have h2 : J ≤ Z := by
      rw [mul_comm Z] at h1
      exact (ENNReal.mul_le_mul_iff_right hK0 hKt).mp h1
    calc Z⁻¹ * J ≤ Z⁻¹ * Z := mul_le_mul_right h2 _
      _ ≤ 1 := ENNReal.inv_mul_le_one Z
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- `E e^{a - b + c} ≤ 1` implies `E a + c ≤ E b`. -/
theorem mean_le [IsProbabilityMeasure P] {a b : Config → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) (hat : ∀ S, a S ≠ ⊤) {c : ℝ}
    (h : ∫⁻ S, (if b S = ⊤ then 0 else
      ENNReal.ofReal (Real.exp ((a S).toReal - (b S).toReal + c))) ∂P ≤ 1) :
    ∫⁻ S, a S ∂P + ENNReal.ofReal c ≤ ∫⁻ S, b S ∂P + ENNReal.ofReal (-c) := by
  have key : ∀ S, a S + (ENNReal.ofReal c + 1) ≤ (if b S = ⊤ then 0 else
      ENNReal.ofReal (Real.exp ((a S).toReal - (b S).toReal + c))) +
        (b S + ENNReal.ofReal (-c)) := by
    intro S
    by_cases hbt : b S = ⊤
    · rw [hbt]; simp
    · rw [if_neg hbt]
      have e1 : a S = ENNReal.ofReal (a S).toReal := (ENNReal.ofReal_toReal (hat S)).symm
      have e2 : b S = ENNReal.ofReal (b S).toReal := (ENNReal.ofReal_toReal hbt).symm
      have n1 : 0 ≤ (a S).toReal := ENNReal.toReal_nonneg
      have n2 : 0 ≤ (b S).toReal := ENNReal.toReal_nonneg
      have n3 := (Real.exp_pos ((a S).toReal - (b S).toReal + c)).le
      have n4 := Real.add_one_le_exp ((a S).toReal - (b S).toReal + c)
      conv_lhs => rw [e1, ← ENNReal.ofReal_one]
      conv_rhs => rw [e2]
      rw [ENNReal.toReal_ofReal n2]
      rcases le_total 0 c with hc | hc
      · rw [ENNReal.ofReal_of_nonpos (show -c ≤ 0 by linarith), add_zero,
          ← ENNReal.ofReal_add hc zero_le_one, ← ENNReal.ofReal_add n1 (by linarith),
          ← ENNReal.ofReal_add n3 n2]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [ENNReal.ofReal_of_nonpos hc, zero_add, ← ENNReal.ofReal_add n1 zero_le_one,
          ← ENNReal.ofReal_add n2 (by linarith), ← ENNReal.ofReal_add n3 (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 := lintegral_mono (μ := P) key
  rw [lintegral_add_left ha, lintegral_const, measure_univ, mul_one,
    lintegral_add_right _ (hb.add_const _), lintegral_add_left hb, lintegral_const, measure_univ,
    mul_one] at h2
  have h3 := h2.trans (add_le_add_left h _)
  rw [← add_assoc, add_comm (1 : ℝ≥0∞)] at h3
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp h3

/-! ### Campbell's formula -/

lemma eq_smul_volume_square (μ : Measure Plane) [μ.IsAddLeftInvariant] (h : μ (square 0 1) ≠ ⊤) :
    μ = μ (square 0 1) • volume := by
  have hint : (interior (square 0 1)).Nonempty := by
    refine ⟨!₂[1 / 2, 1 / 2], mem_interior.mpr ⟨{x : Plane | ∀ i, 0 < x i ∧ x i < 1}, ?_, ?_, ?_⟩⟩
    · intro x hx i
      have := hx i
      exact ⟨this.1.le, by simpa using this.2⟩
    · have e : {x : Plane | ∀ i, 0 < x i ∧ x i < 1} =
          ⋂ i : Fin 2, {x : Plane | 0 < x i ∧ x i < 1} := by ext x; simp
      rw [e]
      exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (continuous_coord i)).inter
        (isOpen_lt (continuous_coord i) continuous_const)
    · intro i; fin_cases i <;> norm_num
  have hK : IsFiniteMeasureOnCompacts μ := ⟨fun K hK =>
    measure_lt_top_of_isCompact_of_isAddLeftInvariant' (U := square 0 1) hint h hK⟩
  have h1 := Measure.isAddLeftInvariant_eq_smul μ volume
  have h2 : μ (square 0 1) = Measure.addHaarScalarFactor μ volume := by
    conv_lhs => rw [h1]
    rw [Measure.smul_apply, volume_square 0 zero_le_one]
    simp
  rw [h2]
  exact h1

/-- Campbell's formula for shift invariant marks. -/
theorem campbell_eq (hP : Stationary P) {g : Config → Plane → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hs : ∀ S z x, g (S.shift z) (x + z) = g S x)
    (hfin : ∫⁻ S, ∫⁻ x in square 0 1, g S x ∂S.meas ∂P ≠ ⊤) {B : Set Plane}
    (hB : MeasurableSet B) :
    ∫⁻ S, ∫⁻ x in B, g S x ∂S.meas ∂P =
      (∫⁻ S, ∫⁻ x in square 0 1, g S x ∂S.meas ∂P) * volume B := by
  haveI := campbell_invariant hP hg hs
  rw [← campbell_apply hg (measurableSet_square 0 1)] at hfin ⊢
  rw [← campbell_apply hg hB]
  conv_lhs => rw [eq_smul_volume_square _ hfin]
  rfl

theorem intensity_eq (hP : Stationary P) (hd : density P ≠ ⊤) {B : Set Plane}
    (hB : MeasurableSet B) : ∫⁻ S, S.meas B ∂P = density P * volume B := by
  have h := campbell_eq hP (g := fun _ _ => 1) measurable_const (fun _ _ _ => rfl)
    (by simp only [setLIntegral_one]; exact hd) hB
  simp only [setLIntegral_one] at h
  exact h

/-- Campbell's formula for deterministic functions. -/
theorem intensity_lintegral (hP : Stationary P) (hd : density P ≠ ⊤) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ S, ∫⁻ x, f x ∂S.meas ∂P = density P * ∫⁻ x, f x := by
  have h : campbell P (fun _ _ => 1) = density P • volume := by
    ext B hB
    rw [campbell_apply measurable_const hB, Measure.smul_apply, smul_eq_mul,
      ← intensity_eq hP hd hB]
    simp only [setLIntegral_one]
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← h, campbell,
    Measure.lintegral_bind (ProbabilityTheory.Kernel.measurable _).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun S => ?_
  have : ProbabilityTheory.Kernel.withDensity Config.ker (fun _ _ => 1) = Config.ker :=
    ProbabilityTheory.Kernel.withDensity_one' Config.ker
  rw [this]
  rfl

end LJ.Local
