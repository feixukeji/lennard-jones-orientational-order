import SunHu.Directions
import SunHu.Translation

/-! Couplings in §§9.1–9.2. The laws, error terms and exceptional
events may depend on the period. No interchange of the s and j limits. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology
noncomputable section
namespace SunHu

structure Trial where
  Ω : Type
  [space : MeasurableSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  before : Ω → Config
  after : Ω → Config
  changes : Ω → Finset Plane
  energy : Ω → ℝ
  bad : Set Ω
  measurable : MeasurableSet bad
  energy_int : Integrable energy law
  edit_int : Integrable (fun x => ((changes x).card : ℝ)) law

attribute [instance] Trial.space Trial.prob
namespace Trial
variable (T : Trial)

def fail := T.law.real T.bad
def spent := ∫ x, ((T.changes x).card:ℝ) ∂T.law
def strain := ∫ x, T.energy x ∂T.law
def loss (l q : ℝ) (s : ℕ) := ∫ x, defect l q s (T.before x) ∂T.law

def Controls (l q : ℝ) (s : ℕ) (cap : ℝ) : Prop :=
  ∀ᵐ x ∂T.law,
    Edits l s (T.before x) (T.after x) (T.changes x) ∧
    0 ≤ T.energy x ∧
    (x ∈ T.bad → Count s (T.after x) ≤ cap) ∧
    (x ∉ T.bad → Aligned l q s (T.after x) (T.energy x))

theorem expectation :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Trial) (l q : ℝ) (s : ℕ) (cap : ℝ),
      0 < l → U.Controls l q s cap →
      U.loss l q s ≤ 12*U.strain + U.fail * cap + K*U.spent := by
  obtain ⟨K,hK,est⟩ := transfer_edits
  refine ⟨K,hK,?_⟩
  intro U l q s cap hl ctrl
  let A (x : U.Ω) := 12*U.energy x
  let B := U.bad.indicator (fun _ => cap)
  let C (x : U.Ω) := K*((U.changes x).card:ℝ)
  have ia : Integrable A U.law := U.energy_int.const_mul 12
  have ib : Integrable B U.law := (integrable_const _).indicator U.measurable
  have ic : Integrable C U.law := U.edit_int.const_mul K
  have iab : Integrable (fun x => A x + B x) U.law := ia.add ib
  have aux : U.loss l q s ≤ ∫ x, A x + B x + C x ∂U.law := by
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => defect_nonneg _ _ _ _))
      (iab.add ic)
    filter_upwards [ctrl] with x hx
    obtain ⟨ed,nonneg,bad,ok⟩ := hx
    apply (est _ q hl _ _ _ _ ed).trans
    apply add_le_add_left
    change defect l q s (U.after x) ≤ A x + B x
    by_cases h : x ∈ U.bad
    · rw [show B x = cap from Set.indicator_of_mem h _]
      unfold defect A
      linarith [bad h,norm_nonneg (G l q s (U.after x))]
    · rw [show B x = 0 from Set.indicator_of_notMem h _,add_zero]
      exact (ok h).loss
  rw [integral_add iab ic,integral_add ia ib] at aux
  dsimp [A,B,C] at aux
  rw [integral_const_mul,integral_indicator_const cap U.measurable,smul_eq_mul,
    integral_const_mul] at aux
  exact aux

end Trial

/-- This accommodates vanishing numerator as well. The lower and
upper estimates for log integrals appear in (4.9) and (5.1). -/
theorem fail_bound {Z bad ref cost gap : ℝ} (hZ : 0 < Z) (hz : 0 ≤ bad)
    (den : ref - cost ≤ Real.log Z)
    (num : 0 < bad → Real.log bad ≤ ref - gap) :
    bad / Z ≤ Real.exp (cost - gap) := by
  rcases hz.eq_or_lt with e|h
  · rw [← e,zero_div]
    exact (Real.exp_pos _).le
  rw [←Real.log_le_iff_le_exp (div_pos h hZ),Real.log_div h.ne' hZ.ne']
  linarith [num h]

theorem fail_limit {a d : ℝ} (hd : 0 < d) {T : ℕ → Trial}
    (h : ∀ᶠ j : ℕ in atTop, (T j).fail ≤ Real.exp (a-d*j)) :
    Tendsto (fun j => (T j).fail) atTop (𝓝 0) := by
  have r : Tendsto (fun j : ℕ => a - d*j) atTop atBot :=
    tendsto_atBot.mpr fun b => by
      filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually
        (eventually_ge_atTop (a-b))] with j hj
      change a-b ≤ d*(j:ℝ) at hj
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (Real.tendsto_exp_atBot.comp r)
    (Eventually.of_forall fun j => measureReal_nonneg) h




/-- Quantitative hypotheses on the finite-period laws before and after
the jumps. The fixed-window convergence is that of the original gas. -/
def Periodic (P : Measure Config) (l q β C : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∃ (T : ℕ → Trial) (cap a d : ℝ), 0 < d ∧
    Tendsto (fun j => (T j).loss l q s) atTop (𝓝 (∫ X, defect l q s X ∂P)) ∧
    ∀ᶠ j : ℕ in atTop, (T j).Controls l q s cap ∧
      (T j).strain ≤ C/β*s^2 ∧ (T j).spent ≤ C/β*s^2 ∧
      (T j).fail ≤ Real.exp (a-d*j)

/-- Passage from the couplings to (9.3). Applies even if each fixed
window needs its own subsequence. -/
theorem nine_three :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : Measure Config) (l q β C : ℝ), 0 < l →
      Periodic P l q β C → ∀ᶠ s : ℕ in atTop,
        (∫ X, defect l q s X ∂P) ≤ D*C/β*s^2 := by
  obtain ⟨K,hK,est⟩ := Trial.expectation
  refine ⟨12+K,by positivity,?_⟩
  intro P l q β C hl h
  filter_upwards [h] with s hs
  obtain ⟨T,cap,a,d,hd,conv,he⟩ := hs
  have f := fail_limit (a:=a) (T:=T) hd (he.mono fun _ hj => hj.2.2.2)
  let u := C/β*s^2
  have g := ((f.mul_const cap).const_add (12*u)).add_const (K*u)
  rw [show (12+K)*C/β*s^2 = 12*u + 0*cap + K*u by unfold u; ring]
  apply le_of_tendsto_of_tendsto conv g
  filter_upwards [he] with j hj
  obtain ⟨ctrl,st,sp,_⟩ := hj
  apply (est _ _ _ _ _ hl ctrl).trans
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left st (by norm_num)) _)
    (mul_le_mul_of_nonneg_left sp hK.le)

def PeriodicInput (p : Powers) (lo hi q : ℝ) : Prop :=
  ∃ K c β₀ : ℝ, 0 < K ∧ 0 < c ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∀ μ ∈ Set.Icc lo hi,
    ∃ P : Measure Config, GibbsState p.m p.n β μ P ∧ Work P ∧
      c ≤ (∫ X, N X ∂P) ∧ Periodic P (p.spacing μ) q β K

theorem block_of_periodic {p : Powers} {lo hi q : ℝ}
    (a : PeriodicInput p lo hi q) : BlockInput p lo hi q := by
  obtain ⟨K,c,β₀,hK,hc,hβ,data⟩ := a
  obtain ⟨D,hD,e⟩ := nine_three
  refine ⟨D*K,c,β₀,by positivity,hc,hβ,?_⟩
  intro β b μ m
  obtain ⟨P,g,w,r,t⟩ := data β b μ m
  let := g.prob
  have ts := w.stationary
  have ni := (count_L2 (p:=p) g ⟨g.prob,ts.shift⟩ (hβ.trans_le b)).integrable (by norm_num)
  exact ⟨P,g,ts,r,from_nine_three ts ni (e P _ _ _ _ (p.spacing_pos μ) t)⟩

theorem theorem11_of_periodic
    (input : ∀ (p : Powers) (lo hi : ℝ), p.e < lo → lo ≤ hi →
      ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q ∈ Set.Ioc (0:ℝ) q₀, PeriodicInput p lo hi q) :
    Theorem11 := by
  apply theorem11_of_blocks
  intro p lo hi h h'
  obtain ⟨q₀,pos,hh⟩ := input p lo hi h h'
  exact ⟨q₀,pos,fun _ u => block_of_periodic (hh _ u)⟩

end SunHu

