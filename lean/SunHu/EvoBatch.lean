import SunHu.EvoRefill

/-! Integrating over centres and summing channels in (8.1).
Measurability is required on labelled sectors only. -/
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Evo.Cloud

abbrev Batch (E Z : Type) := Z → Rule E

variable {E Z : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]

def M₄ (p : Batch E Z) :=
  ∀ (I J H : Type) [Fintype I] [Fintype J] [Fintype H],
    Measurable fun w : Z × (I → E) × (J → E) × (H → E) =>
      p w.1 (pack w.2.1) (pack w.2.2.1) (pack w.2.2.2)

def group (ν : Measure Z) (p : Batch E Z) : Rule E :=
  fun c a d => ∫⁻ z, p z c a d ∂ν

variable (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure Z) [SFinite ν] {p : Batch E Z}

theorem M₄.grouped (m : M₄ p) : M₃ (group ν p) := by
  intro I J H _ _ _
  exact ((m I J H).comp measurable_swap).lintegral_prod_right'

theorem M₄.slice (m : M₄ p) (c a : Cloud E) (H : Type) [Fintype H] :
    Measurable (fun w : Z × (H → E) => p w.1 c a (pack w.2)) := by
  obtain ⟨x,ex⟩ := choose_labels c
  obtain ⟨y,ey⟩ := choose_labels a
  rw [←ex,←ey]
  exact (m _ _ H).comp
    (measurable_fst.prodMk ((measurable_const (a:=x)).prodMk
      ((measurable_const (a:=y)).prodMk measurable_snd)))

theorem M₄.point (m : M₄ p) (c a d : Cloud E) :
    Measurable (fun z => p z c a d) := by
  obtain ⟨w,e⟩ := choose_labels d
  rw [←e]
  exact (m.slice c a _).comp (measurable_id.prodMk (measurable_const (a:=w)))

theorem M₄.swap (m : M₄ p) (c a : Cloud E) :
    (∫⁻ d, group ν p c a d ∂gas μ) =
      ∫⁻ z, ∫⁻ d, p z c a d ∂gas μ ∂ν := by
  have e (z : Z) : Measurable (p z c a) := by
    apply from_labels
    intro H _
    exact (m.slice c a H).comp (measurable_const.prodMk measurable_id)
  rw [sector μ (((m.grouped ν).right c).left a)]
  simp_rw [sector μ (e _)]
  have f (n : ℕ) : Measurable (fun z => (n.factorial:ℝ≥0∞)⁻¹ *
      ∫⁻ y, p z c a (pack y) ∂sect μ n) :=
    measurable_const.mul (m.slice c a _).lintegral_prod_right'
  rw [lintegral_tsum (fun n => (f n).aemeasurable)]
  apply tsum_congr
  intro n
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
  congr 1
  exact (lintegral_lintegral_swap (f:=fun z (y : Fin n → E) => p z c a (pack y))
    (m.slice c a _).aemeasurable).symm

def sizeAt (μ : Measure E) (p : Batch E Z) (x : Cloud E) (z : Z) :=
  eraseSum (fun c a => ∫⁻ d, p z c a d ∂gas μ) x

theorem M₄.mass (m : M₄ p) (x : Cloud E) :
    eraseSum (fun c a => ∫⁻ d, group ν p c a d ∂gas μ) x =
      ∫⁻ z, sizeAt μ p x z ∂ν := by
  have q (c a : Cloud E) : Measurable (fun z => ∫⁻ d, p z c a d ∂gas μ) := by
    have e (z : Z) : Measurable (p z c a) :=
      from_labels (fun H _ => (m.slice c a H).comp (measurable_const.prodMk measurable_id))
    simp_rw [sector μ (e _)]
    exact Measurable.tsum fun i => measurable_const.mul (m.slice c a _).lintegral_prod_right'
  simp only [sizeAt,eraseSum,m.swap μ ν]
  rw [lintegral_finsetSum _ (fun _ _ => q _ _)]

theorem M₄.bounded {L : ℝ} (m : M₄ p) (l : 0 < L)
    (h : ∀ x : Cloud E, (∫⁻ z, sizeAt μ p x z ∂ν) ≤ ENNReal.ofReal L) :
    Bounded μ (group ν p) L :=
  ⟨m.grouped ν,l,fun x => (m.mass μ ν x).trans_le (h _)⟩

variable {μ : Measure E} [IsFiniteMeasure μ] {ν : Measure Z} [SFinite ν]
  [MeasurableEq E] {L : ℝ}
omit [SFinite ν] in
theorem support (b : Bounded μ (group ν p) L) (x : Cloud E)
    {P : Cloud E → Prop} (m : MeasurableSet {y | P y})
    (h : ∀ z c a d, join c a = x → p z c a d ≠ 0 → P (join c d)) :
    ∀ᵐ y ∂b.rate.k x, P y := by
  rw [ae_iff]
  have n : MeasurableSet {y | ¬P y} := m.compl
  rw [←lintegral_indicator_one n,b.integral (measurable_one.indicator n)]
  apply sum_eq_zero
  intro D y
  let c : Cloud E := ⟨x.pts \ D⟩
  have e : join c ⟨D⟩ = x := by
    ext a
    have z := mem_powerset.mp y
    simp [c,join]
    grind
  apply (lintegral_congr (g:=fun _ => 0) ?_).trans lintegral_zero
  intro d
  by_cases p' : P (join c d)
  · rw [Set.indicator_of_notMem (show join c d ∉ {y | ¬P y} from not_not.mpr p'),mul_zero]
  have a : group ν p c ⟨D⟩ d = 0 := by
    apply (lintegral_congr (g:=fun _ => 0) ?_).trans lintegral_zero
    exact fun z => by_contra (fun t => p' (h z _ _ _ e t))
  change group ν p c ⟨D⟩ d * _ = _
  rw [a,zero_mul]

end SunHu.Evo.Cloud

