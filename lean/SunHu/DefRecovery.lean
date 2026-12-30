import SunHu.DefMass

/-! §6.2. The unrestricted old output can be estimated by summing
images of coordinate charts. The bound depends on the overlap at each
output, even when the number of charts is very large. -/
open MeasureTheory Real Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Defect

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {ξ : Measure Y} {T : X → Y} {K : ℝ}

/-- Each piece is dominated by the reference measure on its image.
The overlap count is the number of possible inverse charts. -/
structure Recovery (ν : Measure X) (ξ : Measure Y) (T : X → Y) (K : ℝ) where
  ι : Type
  [fi : Fintype ι]
  source : ι → Set X
  image : ι → Set Y
  measurable : Measurable T
  target : ∀ i, MeasurableSet (image i)
  total : ∀ x, ∃ i, x ∈ source i
  branch : ∀ i, (ν.restrict (source i)).map T ≤ ξ.restrict (image i)
  count : ∀ y, ((univ.filter (fun i => y ∈ image i)).card:ℝ) ≤ K

attribute [instance] Recovery.fi

theorem Recovery.bound (a : Recovery ν ξ T K) :
    ν.map T ≤ ENNReal.ofReal K • ξ := by
  apply Measure.le_iff.mpr
  intro A ma
  rw [Measure.map_apply a.measurable ma,Measure.smul_apply,smul_eq_mul]
  let B := fun i => T ⁻¹' A ∩ a.source i
  have cover : T ⁻¹' A ⊆ ⋃ i, B i := by
    intro x h
    obtain ⟨i,e⟩ := a.total x
    exact Set.mem_iUnion.mpr ⟨i,h,e⟩
  have piece (i) (_ : i ∈ (univ : Finset a.ι)) :
      ν (B i) ≤ ∫⁻ y in A, (a.image i).indicator 1 y ∂ξ := by
    have k := Measure.le_iff.mp (a.branch i) A ma
    rw [Measure.map_apply a.measurable ma,
      Measure.restrict_apply (a.measurable ma),Measure.restrict_apply ma] at k
    rw [lintegral_indicator_one (a.target i),Measure.restrict_apply (a.target i),Set.inter_comm]
    exact k
  apply ((measure_mono cover).trans (measure_iUnion_fintype_le ν B)).trans
  apply (sum_le_sum piece).trans
  rw [←lintegral_finsetSum _ (fun i _ => measurable_one.indicator (a.target i)),
      ←setLIntegral_const A]
  apply lintegral_mono
  intro y
  simp only [Set.indicator,Pi.one_apply,sum_boole]
  have b := ENNReal.ofReal_le_ofReal (a.count y)
  rw [ENNReal.ofReal_natCast] at b
  exact b

theorem Recovery.weight (a : Recovery ν ξ T K) (p : 0 < K)
    {w : Y → ℝ} (nw : ∀ y, 0 ≤ w y) (mw : Measurable w) (iw : Integrable w ξ)
    {f : X → ℝ} (nf : ∀ᵐ x ∂ν, 0 ≤ f x) (le : ∀ᵐ x ∂ν, f x ≤ w (T x)) :
    (∫ x, f x ∂ν) ≤ K * ∫ y, w y ∂ξ := by
  have ig := iw.smul_measure (c:=ENNReal.ofReal K) ENNReal.ofReal_ne_top
  have z := (ig.mono_measure a.bound).comp_measurable a.measurable
  apply (integral_mono_of_nonneg nf z le).trans
  rw [show (∫ x, (w ∘ T) x ∂ν) = ∫ y, w y ∂ν.map T from
    (integral_map a.measurable.aemeasurable mw.aestronglyMeasurable).symm]
  apply (integral_mono_measure a.bound (ae_of_all _ nw) ig).trans
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal p.le]

def freeScore (ν : Measure X) (ρ f : X → ℝ) :=
  ∫ x, ρ x*(log (f x) - log (ρ x)) ∂ν

theorem free_le {ρ f : X → ℝ} (nr : ∀ᵐ x ∂ν, 0 ≤ ρ x)
    (ir : Integrable ρ ν) (pr : (∫ x, ρ x ∂ν) = 1)
    (nf : ∀ᵐ x ∂ν, 0 ≤ f x) (inf : Integrable f ν)
    (af : ∀ᵐ x ∂ν, 0 < ρ x → 0 < f x)
    (is : Integrable (fun x => ρ x*(log (f x)-log (ρ x))) ν)
    {Z : ℝ} (p : 0 < Z) (w : (∫ x, f x ∂ν) ≤ Z) :
    freeScore ν ρ f ≤ log Z := by
  have a : ∀ᵐ x ∂ν, ρ x*(log (f x)-log (ρ x)) - ρ x*log Z ≤ f x/Z-ρ x := by
    filter_upwards [nr,nf,af] with x h k l
    rcases h.eq_or_lt with z|g
    · rw [←z,zero_mul,zero_mul,sub_zero,sub_zero]
      exact div_nonneg k p.le
    have b := l g
    have t := log_le_sub_one_of_pos (div_pos (div_pos b p) g)
    rw [log_div (by positivity) g.ne',log_div b.ne' p.ne'] at t
    have u := mul_le_mul_of_nonneg_left t g.le
    rw [mul_sub (ρ x) (_/ρ x),mul_div_cancel₀ _ g.ne'] at u
    linarith
  have m := integral_mono_ae (is.sub (ir.mul_const _)) ((inf.div_const _).sub ir) a
  simp only [Pi.sub_apply,integral_sub is (ir.mul_const _),
    integral_sub (inf.div_const _) ir,integral_div,integral_mul_const,pr,one_mul] at m
  unfold freeScore
  linarith [(div_le_one p).mpr w]


theorem Recovery.entropy (a : Recovery ν ξ T K) (p : 0 < K)
    {w : Y → ℝ} (nw : ∀ y, 0 ≤ w y) (mw : Measurable w) (iw : Integrable w ξ)
    (wp : 0 < ∫ y, w y ∂ξ)
    {f : X → ℝ} (nf : ∀ᵐ x ∂ν, 0 ≤ f x) (inf : Integrable f ν)
    (le : ∀ᵐ x ∂ν, f x ≤ w (T x))
    {ρ : X → ℝ} (nr : ∀ᵐ x ∂ν, 0 ≤ ρ x)
    (ir : Integrable ρ ν) (pr : (∫ x, ρ x ∂ν) = 1)
    (af : ∀ᵐ x ∂ν, 0 < ρ x → 0 < f x)
    (is : Integrable (fun x => ρ x*(log (f x)-log (ρ x))) ν) :
    freeScore ν ρ f ≤ log (∫ y, w y ∂ξ) + log K := by
  have e := free_le nr ir pr nf inf af is (mul_pos p wp) (a.weight p nw mw iw nf le)
  rw [log_mul p.ne' wp.ne',add_comm] at e
  exact e

/-- A periodic comparison with a specified defect image. The old
mass need not be positive unless a channel has a positive old input. -/
structure PeriodicOutput {β μ : ℝ} (book : Book β μ) (K score : ℝ) where
  X : Type
  Y : Type
  [sx : MeasurableSpace X]
  [sy : MeasurableSpace Y]
  ν : Measure X
  ξ : Measure Y
  T : X → Y
  recovery : Recovery ν ξ T K
  w : Y → ℝ
  f : X → ℝ
  ρ : X → ℝ
  nw : ∀ y, 0 ≤ w y
  mw : Measurable w
  iw : Integrable w ξ
  eq : (∫ y, w y ∂ξ) = book.mass
  nf : ∀ᵐ x ∂ν, 0 ≤ f x
  inf : Integrable f ν
  le : ∀ᵐ x ∂ν, f x ≤ w (T x)
  nr : ∀ᵐ x ∂ν, 0 ≤ ρ x
  ir : Integrable ρ ν
  law : (∫ x, ρ x ∂ν) = 1
  ac : ∀ᵐ x ∂ν, 0 < ρ x → 0 < f x
  finite : Integrable (fun x => ρ x*(log (f x)-log (ρ x))) ν
  value : score = freeScore ν ρ f

attribute [instance] PeriodicOutput.sx PeriodicOutput.sy

variable {b : Bounds} {β μ d : ℝ} {s : Stage b β μ} {j : ℕ} {book : Book β μ}

theorem PeriodicOutput.bound {score : ℝ} (q : PeriodicOutput book K score) (p : 0 < K) :
    0 < book.mass ∧ score ≤ log book.mass + log K := by
  have m := q.recovery.weight p q.nw q.mw q.iw q.nf q.le
  have pos : 0 < ∫ x, q.f x ∂q.ν := by
    by_contra! e
    have eq := le_antisymm e (integral_nonneg_of_ae q.nf)
    have h := (integral_eq_zero_iff_of_nonneg_ae q.nf q.inf).mp eq
    have z : q.ρ =ᵐ[q.ν] 0 := by
      filter_upwards [q.ac,h,q.nr] with x h f a
      change q.f x = 0 at f
      exact le_antisymm (le_of_not_gt (fun b => (h b).ne' f)) a
    have y := q.law
    rw [integral_congr_ae z] at y
    change (∫ _ : q.X, (0:ℝ) ∂q.ν) = 1 at y
    rw [integral_zero] at y
    exact zero_ne_one y
  have r := pos_of_mul_pos_right (pos.trans_le m) p.le
  rw [q.value,←q.eq]
  exact ⟨r,q.recovery.entropy p q.nw q.mw q.iw r q.nf q.inf q.le q.nr q.ir q.law q.ac q.finite⟩

theorem Encoded.output (e : Encoded s j book) (r : b.Ready β d)
    {a : Constants} (c : Compatible b d a) {K C periodic : ℝ}
    (fit : 0 < C) (cap : log C + 2*log 100 ≤ K) (h : 2 ≤ K)
    (q : PeriodicOutput book (C*(b.g.M β j)^2) periodic) :
    periodic ≤ s.reference j - Gain.saving a.c₀ a.c₂ β j +
      K*(1+log (Scale.R β a.B j)) := by
  have p := (zero_lt_one.trans_le r.large).trans_le (b.g.M_big r.large j)
  obtain ⟨mass,hq⟩ := q.bound (by positivity)
  exact e.periodic r c mass fit cap h hq

end SunHu.Defect
