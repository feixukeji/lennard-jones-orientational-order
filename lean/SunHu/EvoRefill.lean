import SunHu.EvoPair

/-! Continuous unordered replacements. The subsets of a configuration
are summed with their actual multiplicities, and new particles are drawn
against unnormalized Poisson integration. -/
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace SunHu.Evo.Cloud

variable {E : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableEq E]
    (μ : Measure E) [IsFiniteMeasure μ]

abbrev Rule (E : Type) := Cloud E → Cloud E → Cloud E → ℝ≥0∞

def redraw (p : Rule E) (x : Cloud E) : Measure (Cloud E) :=
  ∑ s ∈ x.pts.powerset, ((gas μ).withDensity
    (p ⟨x.pts \ s⟩ ⟨s⟩)).map (join ⟨x.pts \ s⟩)

variable {p q : Rule E}

omit [MeasurableEq E] [IsFiniteMeasure μ] in
theorem redraw_int (m : M₃ p) {f : Cloud E → ℝ≥0∞} (mf : Measurable f) (x : Cloud E) :
    ∫⁻ y, f y ∂redraw μ p x =
      eraseSum (fun c a => ∫⁻ d, p c a d * f (join c d) ∂gas μ) x := by
  rw [redraw,lintegral_finsetSum_measure,eraseSum]
  apply sum_congr rfl
  intro s _
  rw [lintegral_map mf (join_fixed _)]
  exact lintegral_withDensity_eq_lintegral_mul _ ((m.right _).left _) (mf.comp (join_fixed _))

theorem redraw_meas (m : M₃ p) : Measurable (redraw μ p) := by
  apply Measure.measurable_of_measurable_coe
  intro A h
  have e (x : Cloud E) : redraw μ p x A =
      eraseSum (fun c a => ∫⁻ d, p c a d*A.indicator 1 (join c d) ∂gas μ) x := by
    rw [←lintegral_indicator_one h,redraw_int μ m (measurable_one.indicator h)]
  simp_rw [e]
  have mp := m.times (measurable_const (a:=1)) (measurable_one.indicator h)
  simp only [one_mul] at mp
  exact (mp.integrate μ).erase

def refill (m : M₃ p) : Kernel (Cloud E) (Cloud E) :=
  ⟨redraw μ p,redraw_meas μ m⟩

theorem refill_mass (m : M₃ p) (x : Cloud E) :
    refill μ m x Set.univ = eraseSum (fun c a => ∫⁻ d, p c a d ∂gas μ) x := by
  simpa only [lintegral_one,mul_one] using!
    redraw_int μ m (f:=fun _ => 1) measurable_const x

structure Bounded (μ : Measure E) (p : Rule E) (L : ℝ) : Prop where
  measurable : M₃ p
  pos : 0 < L
  bound : ∀ x, eraseSum (fun c a => ∫⁻ d, p c a d ∂gas μ) x ≤ ENNReal.ofReal L

variable {μ : Measure E} [IsFiniteMeasure μ] {L S : ℝ}

def Bounded.rate (b : Bounded μ p L) : Rate (Cloud E) :=
  ⟨refill μ b.measurable,L,b.pos,fun x => (refill_mass μ _ x).le.trans (b.bound _)⟩

theorem Bounded.exit (b : Bounded μ p L) (x : Cloud E) :
    b.rate.exit x = (eraseSum (fun c a => ∫⁻ d, p c a d ∂gas μ) x).toReal :=
  congrArg ENNReal.toReal (refill_mass μ b.measurable x)

theorem Bounded.integral (b : Bounded μ p L) {g : Cloud E → ℝ≥0∞} (mg : Measurable g)
    (x : Cloud E) :
    ∫⁻ y, g y ∂b.rate.k x =
      eraseSum (fun c a => ∫⁻ d, p c a d * g (join c d) ∂gas μ) x :=
  redraw_int μ b.measurable mg x

theorem Bounded.joint [NullSingletonClass μ] (b : Bounded μ p L)
    {F G : Cloud E → ℝ≥0∞} (m : Measurable F) (n : Measurable G) :
    (∫⁻ x, F x * ∫⁻ y, G y ∂b.rate.k x ∂gas μ) =
      ∫⁻ c, ∫⁻ a, ∫⁻ d, F (join c a) * (p c a d * G (join c d)) ∂gas μ ∂gas μ ∂gas μ := by
  have e := (b.measurable.times m n).integrate μ
  rw [← M₂.split μ e]
  apply lintegral_congr
  intro x
  rw [b.integral n,eraseSum,eraseSum,mul_sum]
  apply sum_congr rfl
  intro a h
  have z := mem_powerset.mp h
  let c : Cloud E := ⟨x.pts \ a⟩
  have equal : join c ⟨a⟩ = x := by
    ext y
    simp [c,join]
    grind
  have v : Measurable (fun d => p c ⟨a⟩ d * G (join c d)) :=
    ((b.measurable.right c).left _).mul (n.comp (join_fixed _))
  rw [show join ⟨x.pts \ a⟩ ⟨a⟩ = x from equal,lintegral_const_mul _ v]




variable [NullSingletonClass μ] {W : Cloud E → ℝ≥0∞}

theorem Bounded.exchange (b : Bounded μ p L) (d : Bounded μ q S)
    (m : Measurable W)
    (balance : ∀ c a z, W (join c a)*p c a z = W (join c z)*q c z a)
    {F G : Cloud E → ℝ≥0∞} (mf : Measurable F) (mg : Measurable G) :
    (∫⁻ x, F x * ∫⁻ y, G y ∂b.rate.k x ∂(gas μ).withDensity W) =
      ∫⁻ y, G y * ∫⁻ x, F x ∂d.rate.k y ∂(gas μ).withDensity W := by
  rw [lintegral_withDensity_eq_lintegral_mul _ m (g:=fun x => F x * ∫⁻ y, G y ∂b.rate.k x)
    (mf.mul (mg.lintegral_kernel (κ:=b.rate.k))),
    lintegral_withDensity_eq_lintegral_mul _ m (g:=fun y => G y * ∫⁻ x, F x ∂d.rate.k y)
      (mg.mul (mf.lintegral_kernel (κ:=d.rate.k)))]
  simp only [Pi.mul_apply,←mul_assoc]
  rw [b.joint (F:=fun x => W x * F x) (m.mul mf) mg,
      d.joint (F:=fun x => W x * G x) (m.mul mg) mf]
  apply lintegral_congr
  intro c
  rw [M₂.swap μ (f:=fun a z => W (join c a)*F (join c a)*(p c a z*G (join c z))) ((b.measurable.times (m.mul mf) mg).right c)]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro a
  calc
    _ = W (join c a)*p c a z*(F (join c a)*G (join c z)) := by ring
    _ = _ := by rw [balance]; ring

theorem Bounded.dual (b : Bounded μ p L) (d : Bounded μ q S)
    (m : Measurable W)
    (balance : ∀ c a z, W (join c a)*p c a z = W (join c z)*q c z a)
    [IsProbabilityMeasure ((gas μ).withDensity W)] :
    Dual ((gas μ).withDensity W) b.rate d.rate := by
  let ν := (gas μ).withDensity W
  intro f g A B a e
  have eq (K : Rate (Cloud E)) {u v : Cloud E → ℝ} {M N : ℝ}
      (hu : Test u M) (hv : Test v N) :
      ENNReal.ofReal (∫ x, u x*K.act v x ∂ν) =
      ∫⁻ x, ENNReal.ofReal (u x) * ∫⁻ y, ENNReal.ofReal (v y) ∂K.k x ∂ν := by
    have z := hu.mul (K.act_test hv)
    rw [ofReal_integral_eq_lintegral_ofReal (z.int _) (ae_of_all _ z.nonneg)]
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (hu.nonneg _),Rate.act,
      ofReal_integral_eq_lintegral_ofReal (hv.int _) (ae_of_all _ hv.nonneg)]
  have t := (eq b.rate a e).trans
    ((b.exchange d m balance a.measurable.ennreal_ofReal e.measurable.ennreal_ofReal).trans
      (eq d.rate e a).symm)
  have l := congrArg ENNReal.toReal t
  rw [ENNReal.toReal_ofReal (integral_nonneg (a.mul (b.rate.act_test e)).nonneg),
    ENNReal.toReal_ofReal (integral_nonneg (e.mul (d.rate.act_test a)).nonneg)] at l
  exact l

end SunHu.Evo.Cloud

