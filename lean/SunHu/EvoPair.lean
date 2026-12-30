import SunHu.EvoCloud

/-! Fubini and the unordered splitting identity in the labelled-sector
sigma-field. Duplicated labels are handled before the null-set reduction. -/
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Evo.Cloud
variable {E : Type} [DecidableEq E] [MeasurableSpace E]

abbrev sect (μ : Measure E) (n : ℕ) := Unordered.tuples μ (Fin n)

variable (μ : Measure E) [IsFiniteMeasure μ]
    {f : Cloud E → Cloud E → ℝ≥0∞}
    {p : Cloud E → Cloud E → Cloud E → ℝ≥0∞}

instance sect_fin (n : ℕ) : IsFiniteMeasure (sect μ n) := by
  unfold sect Unordered.tuples
  infer_instance

omit [IsFiniteMeasure μ] in
theorem sector {g : Cloud E → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ x, g x ∂gas μ) =
      ∑' i : ℕ, (i.factorial:ℝ≥0∞)⁻¹ * ∫⁻ y, g (pack y) ∂sect μ i := gas_integral μ m

theorem M₂.integrate (m : M₂ f) :
    Measurable (fun x => ∫⁻ y, f x y ∂gas μ) := by
  apply from_labels
  intro I _
  simp_rw [sector μ (m.left _)]
  exact Measurable.tsum fun i => measurable_const.mul
    ((m I (Fin i)).lintegral_prod_right' (ν:=sect μ i))

theorem M₃.integrate (m : M₃ p) :
    M₂ (fun x y => ∫⁻ z, p x y z ∂gas μ) := by
  intro I J _ _
  have k (x y) := (m.right x).left y
  simp_rw [sector μ (k _ _)]
  have a (i : ℕ) : Measurable (fun w : ((I → E) × (J → E)) × (Fin i → E) =>
      p (pack w.1.1) (pack w.1.2) (pack w.2)) :=
    (m I J (Fin i)).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact Measurable.tsum fun i => measurable_const.mul ((a i).lintegral_prod_right' (ν:=sect μ i))

theorem M₂.pairs (m : M₂ f) :
    (∫⁻ x, ∫⁻ y, f x y ∂gas μ ∂gas μ) =
      Unordered.pairIntegral μ (fun a c => f ⟨a⟩ ⟨c⟩) := by
  rw [sector μ (m.integrate μ)]
  apply tsum_congr
  intro n
  have b (l : ℕ) : Measurable (fun x : Fin n → E =>
      (l.factorial:ℝ≥0∞)⁻¹ * ∫⁻ y, f (pack x) (pack y) ∂sect μ l) :=
    measurable_const.mul ((m _ (Fin l)).lintegral_prod_right' (ν:=sect μ l))
  simp_rw [sector μ (m.left _)]
  rw [lintegral_tsum (fun l => (b l).aemeasurable),← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  have t := lintegral_prod (μ:=sect μ n) (ν:=sect μ l) _
    (m (Fin n) (Fin l)).aemeasurable
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by positivity)),mul_assoc,←t]
  rfl

theorem M₂.swap (m : M₂ f) :
    (∫⁻ x, ∫⁻ y, f x y ∂gas μ ∂gas μ) =
    (∫⁻ y, ∫⁻ x, f x y ∂gas μ ∂gas μ) := by
  rw [m.pairs μ,m.symm.pairs μ,Unordered.pairIntegral,Unordered.pairIntegral,
    ENNReal.tsum_comm]
  refine tsum_congr fun n => tsum_congr fun l => ?_
  rw [mul_comm (l.factorial:ℝ≥0∞)⁻¹]
  have a := lintegral_prod_symm (μ:=sect μ l) (ν:=sect μ n) _
    (m (Fin l) (Fin n)).aemeasurable
  have b := lintegral_prod (μ:=sect μ n) (ν:=sect μ l) _
    (m.symm (Fin n) (Fin l)).aemeasurable
  congr 1
  exact a.trans b.symm

def eraseSum (f : Cloud E → Cloud E → ℝ≥0∞) (x : Cloud E) :=
  ∑ d ∈ x.pts.powerset, f ⟨x.pts \ d⟩ ⟨d⟩

section
variable {I : Type} [Fintype I] [DecidableEq I]

def saturated (x : I → E) (D : Finset I) :=
  ∀ i j, x i = x j → i ∈ D → j ∈ D

omit [MeasurableSpace E] [Fintype I] [DecidableEq I] in
theorem sat_iff (x : I → E) (D : Finset I) (h : saturated x D) (i : I) :
    x i ∈ D.image x ↔ i ∈ D := by
  constructor
  · intro k
    obtain ⟨j,m,e⟩ := mem_image.mp k
    exact h j i e m
  · exact fun k => mem_image_of_mem x k

omit [MeasurableSpace E] in
theorem sat_erase (x : I → E) (D : Finset I) (h : saturated x D) :
    univ.image x \ D.image x = (univ \ D).image x := by
  ext a
  constructor
  · intro e
    obtain ⟨t,n⟩ := mem_sdiff.mp e
    obtain ⟨i,k,rfl⟩ := mem_image.mp t
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨k,mt (sat_iff x D h i).mpr n⟩, rfl⟩
  · intro e
    obtain ⟨i,k,rfl⟩ := mem_image.mp e
    exact mem_sdiff.mpr ⟨mem_image_of_mem x (mem_univ _),mt (sat_iff x D h i).mp (mem_sdiff.mp k).2⟩


omit [MeasurableSpace E] in
theorem erase_label (f : Cloud E → Cloud E → ℝ≥0∞) (x : I → E) :
    eraseSum f (pack x) =
      ∑ D : Finset I, if saturated x D then f ⟨(univ \ D).image x⟩ ⟨D.image x⟩ else 0 := by
  rw [←sum_filter]
  symm
  refine sum_bij (fun D _ => D.image x) ?_ ?_ ?_ ?_
  · intro D _
    exact mem_powerset.mpr (image_mono x (subset_univ D))
  · intro D h C k e
    ext i
    rw [←sat_iff x D (mem_filter.mp h).2 i,
      ←sat_iff x C (mem_filter.mp k).2 i,e]
  · intro B h
    let D := univ.filter fun i => x i ∈ B
    have s : saturated x D := by
      intro i j e hi
      exact mem_filter.mpr ⟨mem_univ _,e ▸ (mem_filter.mp hi).2⟩
    refine ⟨D,mem_filter.mpr ⟨mem_univ _,s⟩,?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨i,e,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp e).2
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_powerset.mp h hz)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  · intro D h
    change _ = f ⟨univ.image x \ D.image x⟩ ⟨D.image x⟩
    rw [sat_erase x D (mem_filter.mp h).2]

theorem M₂.label (m : M₂ f) (D : Finset I) :
    Measurable (fun x : I → E => f ⟨(univ \ D).image x⟩ ⟨D.image x⟩) := by
  simp_rw [subset_pack]
  exact (m ↥(univ \ D) D).comp (f:=fun x : I → E => ((fun i : ↥(univ \ D) => x i),(fun i : D => x i))) ((Measurable.of_eval fun i : ↥(univ \ D) =>
    measurable_pi_apply i.val).prodMk (Measurable.of_eval fun i : D => measurable_pi_apply i.val))

variable [MeasurableEq E]
omit [Fintype I] [DecidableEq I] [DecidableEq E] in
theorem sat_meas [Countable I] (D : Finset I) : MeasurableSet {x : I → E | saturated x D} := by
  simp only [saturated,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or]
  exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.union
    (MeasurableSet.const _)

theorem M₂.erase (m : M₂ f) : Measurable (eraseSum f) := by
  apply from_labels
  intro J _
  simp_rw [erase_label]
  exact measurable_sum _ fun D _ => Measurable.ite (sat_meas D) (m.label D) measurable_const

end

theorem M₂.split [MeasurableEq E] [NullSingletonClass μ] (m : M₂ f) :
    (∫⁻ x, eraseSum f x ∂gas μ) = ∫⁻ c, ∫⁻ a, f c a ∂gas μ ∂gas μ := by
  rw [gas_integral μ m.erase,m.swap μ,m.symm.pairs μ]
  exact Unordered.split μ (fun a c => f ⟨c⟩ ⟨a⟩) (fun _ D => m.label D)

end SunHu.Evo.Cloud

