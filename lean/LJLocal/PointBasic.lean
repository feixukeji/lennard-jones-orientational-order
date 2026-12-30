import LJLocal.StatementPoint
import LJ.Energy
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Configurations as a kernel; measurability; Campbell measures
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace LJ.Local

open LJ

namespace Config

variable (S : Config)

lemma ext' {S T : Config} (h : S.1 = T.1) : S = T := Subtype.ext h

lemma countable : S.1.Countable := by
  have h : S.1 = ⋃ n : ℕ, S.1 ∩ Metric.closedBall 0 (n : ℝ) := by
    rw [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  rw [h]
  exact countable_iUnion fun n => (S.2 n).countable

lemma measurableSet_carrier : MeasurableSet S.1 := S.countable.measurableSet

lemma measurable_meas : Measurable Config.meas := comap_measurable _

lemma lintegral_meas (f : Plane → ℝ≥0∞) : ∫⁻ x, f x ∂S.meas = ∑' x : S.1, f x := by
  rw [meas, lintegral_countable _ S.countable]
  simp

lemma meas_apply {B : Set Plane} (hB : MeasurableSet B) :
    S.meas B = Measure.count (B ∩ S.1) := by rw [meas, Measure.restrict_apply hB]

lemma mem_trace {M : ℝ} {x : Plane} : x ∈ S.trace M ↔ x ∈ S.1 ∧ ‖x‖ ≤ M := by
  rw [trace, Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]

lemma meas_ball (M : ℝ) : S.meas (Metric.closedBall 0 M) = ((S.trace M).card : ℝ≥0∞) := by
  rw [S.meas_apply measurableSet_closedBall, inter_comm, ← (S.2 M).coe_toFinset,
    Measure.count_apply_finset]
  rfl

lemma setLIntegral_ball (M : ℝ) (f : Plane → ℝ≥0∞) :
    ∫⁻ x in Metric.closedBall 0 M, f x ∂S.meas = ∑ x ∈ S.trace M, f x := by
  rw [meas, Measure.restrict_restrict measurableSet_closedBall, inter_comm,
    ← (S.2 M).coe_toFinset, lintegral_finset]
  simp [trace]

lemma sum_pts {A : Type*} [AddCommMonoid A] (M : ℝ) (f : Plane → A) :
    ∑ i, f (S.pts M i) = ∑ x ∈ S.trace M, f x := by
  unfold pts
  rw [Equiv.sum_comp (S.trace M).equivFin.symm fun x => f x.1, Finset.sum_coe_sort]

lemma pts_injective (M : ℝ) : Function.Injective (S.pts M) := fun _ _ e =>
  (S.trace M).equivFin.symm.injective (Subtype.ext e)

lemma pts_mem (M : ℝ) (i) : S.pts M i ∈ S.trace M := ((S.trace M).equivFin.symm i).2

lemma exists_pts {M : ℝ} {x : Plane} (hx : x ∈ S.trace M) : ∃ i, S.pts M i = x :=
  ⟨(S.trace M).equivFin ⟨x, hx⟩, by simp [pts]⟩

lemma meas_shift (z : Plane) (f : Plane → ℝ≥0∞) :
    ∫⁻ x, f x ∂(S.shift z).meas = ∫⁻ x, f (x + z) ∂S.meas := by
  rw [lintegral_meas, lintegral_meas]
  exact ((Equiv.Set.image (fun x => x + z) S.1 (add_left_injective z)).tsum_eq
    fun y : (S.shift z).1 => f y.1).symm

lemma shift_shift (z w : Plane) : (S.shift z).shift w = S.shift (z + w) := by
  apply ext'
  simp only [shift, image_image, add_assoc]

lemma shift_zero : S.shift 0 = S := by
  apply ext'
  simp [shift]

lemma mem_shift {z x : Plane} : x + z ∈ (S.shift z).1 ↔ x ∈ S.1 :=
  (add_left_injective z).mem_set_image

/-- The kernel `S ↦ ∑_{x ∈ S} δ_x`. -/
noncomputable def ker : Kernel Config Plane := ⟨meas, measurable_meas⟩

lemma ker_apply : ker S = S.meas := rfl

lemma meas_lt_top_of_bdd {r : ℝ} {B : Set Plane} (hB : B ⊆ Metric.closedBall 0 r) :
    S.meas B < ⊤ := by
  refine (measure_mono hB).trans_lt ?_
  rw [S.meas_ball]
  exact ENNReal.natCast_lt_top _

/-- An everywhere finite kernel is s-finite. -/
lemma sfinite_of_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (κ : Kernel α β)
    (h : ∀ a, κ a univ < ⊤) : IsSFiniteKernel κ := by
  classical
  have hm : Measurable fun a => κ a univ := κ.measurable_coe MeasurableSet.univ
  set s : ℕ → Set α := fun n => {a | (n : ℝ≥0∞) ≤ κ a univ ∧ κ a univ < n + 1} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n =>
    (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hfin : ∀ n, IsFiniteKernel (Kernel.piecewise (hsm n) κ 0) := fun n => by
    refine ⟨⟨n + 1, by simp [ENNReal.add_lt_top], fun a => ?_⟩⟩
    rw [Kernel.piecewise_apply]
    split_ifs with ha
    · exact ha.2.le
    · simp
  have he : κ = Kernel.sum fun n => Kernel.piecewise (hsm n) κ 0 := by
    ext a B hB
    rw [Kernel.sum_apply' _ _ hB]
    have hreal : κ a univ = ENNReal.ofReal (κ a univ).toReal := (ENNReal.ofReal_toReal (h a).ne).symm
    rw [tsum_eq_single ⌊(κ a univ).toReal⌋₊]
    · rw [Kernel.piecewise_apply, if_pos]
      constructor
      · rw [hreal, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        exact Nat.floor_le ENNReal.toReal_nonneg
      · rw [hreal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        exact Nat.lt_floor_add_one _
    · intro n hn
      rw [Kernel.piecewise_apply, if_neg]
      · simp
      · rintro ⟨h1, h2⟩
        refine hn ?_
        symm
        rw [Nat.floor_eq_iff ENNReal.toReal_nonneg]
        constructor
        · have := ENNReal.toReal_mono (h a).ne h1
          simpa using this
        · have := (ENNReal.toReal_lt_toReal (h a).ne (by simp [ENNReal.add_eq_top])).mpr h2
          rwa [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast,
            ENNReal.toReal_one] at this
  rw [he]
  infer_instance

instance : IsSFiniteKernel ker := by
  set A : ℕ → Set Plane := fun n => {x | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < n + 1} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => hij ?_
    have h1 := (Nat.floor_eq_iff (norm_nonneg x)).mpr hx
    have h2 := (Nat.floor_eq_iff (norm_nonneg x)).mpr hy
    omega
  have hU : ⋃ n, A n = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one _⟩
  have hs : ∀ n, IsSFiniteKernel (ker.restrict (hAm n)) := fun n => by
    refine sfinite_of_finite _ fun S => ?_
    rw [Kernel.restrict_apply, Measure.restrict_apply_univ, ker_apply]
    refine S.meas_lt_top_of_bdd (r := n + 1) fun x hx => ?_
    exact mem_closedBall_zero_iff.mpr hx.2.le
  have he : ker = Kernel.sum fun n => ker.restrict (hAm n) := by
    ext S : 1
    rw [Kernel.sum_apply]
    simp only [Kernel.restrict_apply]
    rw [← Measure.restrict_iUnion hd hAm, hU, Measure.restrict_univ]
  rw [he]
  infer_instance

/-- Integrals over the points of a configuration are measurable. -/
lemma measurable_lintegral {α : Type*} [MeasurableSpace α] {c : α → Config} (hc : Measurable c)
    {f : α → Plane → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => ∫⁻ x, f a x ∂(c a).meas := by
  have := Measurable.lintegral_kernel_prod_right (κ := ker.comap c hc) hf
  exact this

lemma measurable_setLIntegral {α : Type*} [MeasurableSpace α] {c : α → Config} (hc : Measurable c)
    {f : α → Plane → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {B : Set Plane}
    (hB : MeasurableSet B) :
    Measurable fun a => ∫⁻ x in B, f a x ∂(c a).meas := by
  have h : ∀ a, ∫⁻ x in B, f a x ∂(c a).meas = ∫⁻ x, B.indicator (f a) x ∂(c a).meas :=
    fun a => (lintegral_indicator hB _).symm
  simp only [h]
  refine measurable_lintegral hc ?_
  have h2 : (Function.uncurry fun a => B.indicator (f a)) =
      (Prod.snd ⁻¹' B).indicator (Function.uncurry f) := by
    funext p
    rfl
  rw [h2]
  exact hf.indicator (measurable_snd hB)

/-- The number of points in a moving set is measurable. -/
lemma measurable_meas_set {α : Type*} [MeasurableSpace α] {c : α → Config} (hc : Measurable c)
    {B : α → Set Plane} (hB : MeasurableSet {p : α × Plane | p.2 ∈ B p.1}) :
    Measurable fun a => (c a).meas (B a) := by
  have h1 : ∀ a, MeasurableSet (B a) := fun a => measurable_prodMk_left hB
  have h : ∀ a, (c a).meas (B a) = ∫⁻ x, (B a).indicator 1 x ∂(c a).meas :=
    fun a => (lintegral_indicator_one (h1 a)).symm
  simp only [h]
  refine measurable_lintegral hc ?_
  have h2 : (Function.uncurry fun a => (B a).indicator (1 : Plane → ℝ≥0∞)) =
      {p : α × Plane | p.2 ∈ B p.1}.indicator 1 := by
    funext p
    rfl
  rw [h2]
  exact measurable_one.indicator hB

lemma measurable_of_meas {α : Type*} [MeasurableSpace α] {c : α → Config}
    (h : ∀ B, MeasurableSet B → Measurable fun a => (c a).meas B) : Measurable c := by
  refine measurable_comap_iff.mpr ?_
  exact Measure.measurable_of_measurable_coe _ h

lemma measurable_shift : Measurable fun p : Config × Plane => p.1.shift p.2 := by
  refine measurable_of_meas fun B hB => ?_
  have h : ∀ p : Config × Plane, (p.1.shift p.2).meas B =
      ∫⁻ x, B.indicator 1 (x + p.2) ∂p.1.meas := fun p => by
    rw [← lintegral_indicator_one hB, meas_shift]
  simp only [h]
  refine measurable_lintegral measurable_fst ?_
  exact (measurable_one.indicator hB).comp (measurable_snd.add (measurable_snd.comp measurable_fst))

lemma measurable_shift' (z : Plane) : Measurable (shift z) :=
  measurable_shift.comp (measurable_id.prodMk measurable_const)

lemma measurable_card (M : ℝ) : Measurable fun S : Config => ((S.trace M).card : ℝ≥0∞) := by
  simp only [← meas_ball]
  exact measurable_meas_set measurable_id (measurable_snd measurableSet_closedBall)

lemma measurable_V : Measurable V := by
  unfold V
  exact ((measurable_id.pow_const 12).inv).sub (((measurable_id.pow_const 6).inv).const_mul 2)

lemma energyIn_eq (M : ℝ) : S.energyIn M =
    ((∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
        (if x = y then 0 else ENNReal.ofReal (V (dist x y))) ∂S.meas ∂S.meas).toReal -
      (∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
        (if x = y then 0 else ENNReal.ofReal (-V (dist x y))) ∂S.meas ∂S.meas).toReal) / 2 := by
  classical
  have h1 : ∀ W : ℝ → ℝ, (∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
      (if x = y then 0 else ENNReal.ofReal (W (dist x y))) ∂S.meas ∂S.meas).toReal =
      ∑ i, ∑ j, if i = j then 0 else max (W (dist (S.pts M i) (S.pts M j))) 0 := by
    intro W
    simp only [setLIntegral_ball]
    rw [← sum_pts, ENNReal.toReal_sum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sum_pts, ENNReal.toReal_sum fun j _ => ?_]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · rw [if_pos (congrArg _ h), if_pos h, ENNReal.toReal_zero]
        · rw [if_neg fun e => h (S.pts_injective M e), if_neg h, ENNReal.toReal_ofReal']
      · split_ifs <;> simp
    · refine ENNReal.sum_ne_top.mpr fun y _ => ?_
      split_ifs <;> simp
  rw [h1 V, h1 fun r => -V r, energyIn, eq_div_iff two_ne_zero, mul_comm,
    ← sum_offdiag_eq_two_energy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rcases le_total 0 (V (dist (S.pts M i) (S.pts M j))) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma measurable_energyIn (M : ℝ) : Measurable fun S : Config => S.energyIn M := by
  have h : ∀ W : ℝ → ℝ, Measurable W → Measurable fun S : Config =>
      ∫⁻ x in Metric.closedBall 0 M, ∫⁻ y in Metric.closedBall 0 M,
        (if x = y then 0 else ENNReal.ofReal (W (dist x y))) ∂S.meas ∂S.meas := by
    intro W hW
    refine measurable_setLIntegral measurable_id ?_ measurableSet_closedBall
    refine measurable_setLIntegral (α := Config × Plane) (c := Prod.fst)
      (f := fun p y => if p.2 = y then 0 else ENNReal.ofReal (W (dist p.2 y))) measurable_fst ?_
      measurableSet_closedBall
    refine Measurable.ite ?_ measurable_const ?_
    · exact measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd
    · exact (hW.comp ((measurable_snd.comp measurable_fst).dist measurable_snd)).ennreal_ofReal
  simp only [energyIn_eq]
  exact ((h V measurable_V).ennreal_toReal.sub
    (h (fun r => -V r) measurable_V.neg).ennreal_toReal).div_const 2

end Config

/-! ### Campbell measures -/

variable {P : Measure Config}

/-- `B ↦ E ∑_{x ∈ X ∩ B} g(X, x)`. -/
noncomputable def campbell (P : Measure Config) (g : Config → Plane → ℝ≥0∞) : Measure Plane :=
  P.bind (Kernel.withDensity Config.ker g)

lemma campbell_apply {g : Config → Plane → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    {B : Set Plane} (hB : MeasurableSet B) :
    campbell P g B = ∫⁻ S, ∫⁻ x in B, g S x ∂S.meas ∂P := by
  rw [campbell, Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  refine lintegral_congr fun S => ?_
  rw [Kernel.withDensity_apply' _ hg]
  rfl

/-- Campbell measures of shift invariant marks are translation invariant. -/
lemma campbell_invariant (hP : Stationary P) {g : Config → Plane → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hs : ∀ S z x, g (S.shift z) (x + z) = g S x) :
    (campbell P g).IsAddLeftInvariant := by
  refine ⟨fun z => ?_⟩
  ext B hB
  have hz : Measurable fun x : Plane => z + x := measurable_const_add z
  rw [Measure.map_apply hz hB, campbell_apply hg (hz hB), campbell_apply hg hB]
  conv_rhs => rw [← hP.shift z]
  have hm : Measurable fun S : Config => ∫⁻ x in B, g S x ∂S.meas :=
    Config.measurable_setLIntegral measurable_id hg hB
  rw [lintegral_map hm (Config.measurable_shift' z)]
  refine lintegral_congr fun S => ?_
  rw [← lintegral_indicator (hz hB), ← lintegral_indicator hB, Config.meas_shift]
  refine lintegral_congr fun x => ?_
  by_cases h : z + x ∈ B
  · rw [indicator_of_mem (show x ∈ (fun x => z + x) ⁻¹' B from h), indicator_of_mem
      (by rwa [add_comm]), hs]
  · rw [indicator_of_notMem (show x ∉ (fun x => z + x) ⁻¹' B from h), indicator_of_notMem
      (by rwa [add_comm])]

/-- A translation invariant measure on the plane which is finite on the unit disc is a multiple of
Lebesgue measure. -/
lemma eq_smul_volume (μ : Measure Plane) [μ.IsAddLeftInvariant]
    (h : μ (Metric.closedBall 0 1) ≠ ⊤) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ = c • volume := by
  have hK : IsFiniteMeasureOnCompacts μ := ⟨fun K hK =>
    measure_lt_top_of_isCompact_of_isAddLeftInvariant' (U := Metric.closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact Metric.nonempty_ball.mpr one_pos) h hK⟩
  exact ⟨_, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul μ volume⟩

end LJ.Local
