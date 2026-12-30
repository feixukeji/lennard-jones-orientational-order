import SunHu.Strain

/-! A second sufficient condition for Theorem 1.1. This version does
not assume that the limit is stationary, tempered or a Gibbs law.
It specifies the inputs to the finite-volume passage separately. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology Real
noncomputable section
namespace SunHu

def FiniteCouplings (a : Constants) (l q β : ℝ) (Q : ℕ → Measure Config) :=
  ∀ᶠ s : ℕ in atTop, ∃ T : ℕ → Trial,
    (∀ j, Measurable (T j).before ∧ (T j).law.map (T j).before = Q j) ∧
    ∀ᶠ j : ℕ in atTop, ∃ n ≥ j,
      (T j).Controls l q s (a.C*s^2) ∧ a.Exceptional β n (T j) ∧
      a.Charge β n s (T j) ∧ (T j).strain ≤
        a.C*(((∫ X, strain l q X ∂Q j) + (log β/β)^2)*s^2 + (T j).spent)

theorem experiments_of_limit {P : Measure Config} [IsProbabilityMeasure P]
    {Q : ℕ → Measure Config} {l q β : ℝ} {a : Constants}
    (hl : 0 < l) (hq : 0 ≤ q) (st : ∀ j, Stationary (Q j))
    (m : Spec.Uniform Q (fun X => N X^2)) (lim : Spec.LocalLimit Q P)
    (fin : FiniteCouplings a l q β Q) (bound : ∫ X, strain l q X ∂P ≤ a.C/β) :
    a.Experiments P l q β := by
  let : ∀ j, IsFiniteMeasure (Q j) := fun j => by let := (st j).prob; infer_instance
  have b := Spec.uniform_dominated m st (strain_meas l q)
    (fun X => (strain_bounds l hq X).1) (fun X => (strain_bounds l hq X).2)
  have g := lim.mean (strain_meas l q) (fun X => (strain_bounds l hq X).1)
    (strain_local l q) b
  filter_upwards [fin] with s hs
  obtain ⟨T,orig,c⟩ := hs
  refine ⟨T,_,_,?_,g,bound,c⟩
  apply (lim.defect_mean m st hl q s).congr
  intro j
  rw [Trial.loss,←(orig j).2,integral_map (orig j).1.aemeasurable
    (defect_meas _ _ _).aestronglyMeasurable]

/-- This is one sufficient route. Bounded local Borel convergence
is stronger than the continuous-test convergence used in the PDF. -/
def Periods (p : Powers) (lo hi q : ℝ) :=
  ∃ a : Constants, ∀ᶠ β : ℝ in atTop, ∀ μ ∈ Set.Icc lo hi,
    ∃ (Q : ℕ → Measure Config) (P : Measure Config),
      IsProbabilityMeasure P ∧ (∀ j, Stationary (Q j)) ∧
      Spec.Uniform Q (fun X => N X^2) ∧
      Spec.LocalLimit Q P ∧ Spec.Comparison Q p β μ ∧
      FiniteCouplings a (p.spacing μ) q β Q ∧
      (GibbsState p.m p.n β μ P → Stationary P →
        (∫ X, strain (p.spacing μ) q X ∂P) ≤ a.C/β)

theorem finite_of_periods {p : Powers} {lo hi q : ℝ} (hq : 0 ≤ q)
    (h : Periods p lo hi q) : FiniteInput p lo hi q := by
  obtain ⟨a,d⟩ := h
  refine ⟨a,?_⟩
  filter_upwards [d,eventually_gt_atTop 0] with β k hb μ hm
  obtain ⟨Q,P,prob,st,m,lim,c,fin,sh⟩ := k μ hm
  obtain ⟨g,s⟩ := lim.gibbs_limit st hb m c
  exact ⟨P,g,s,experiments_of_limit (p.spacing_pos μ) hq st m lim fin (sh g s)⟩

def PeriodHypotheses : Prop :=
  ∀ (p : Powers) (lo hi : ℝ), p.e < lo → lo ≤ hi →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q ∈ Set.Ioc (0:ℝ) q₀, Periods p lo hi q

/-- A short formal interface at the end of §9.2. Supply just an
unconditioned stationary Gibbs law with (9.3). -/
def OrderInput (p : Powers) (lo hi q : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop, ∀ μ ∈ Set.Icc lo hi,
    ∃ P : Measure Config, GibbsState p.m p.n β μ P ∧ Stationary P ∧
      ∀ᶠ s : ℕ in atTop, ∫ X, defect (p.spacing μ) q s X ∂P ≤ K/β*s^2

theorem from_nine_two {p : Powers} {lo hi q : ℝ} (gap : p.e < lo)
    (h : OrderInput p lo hi q) : InRange p lo hi q := by
  apply from_blocks
  obtain ⟨K,hk,d⟩ := h
  obtain ⟨c,hc,e⟩ := Droplet.density_lower gap
  obtain ⟨b,hb⟩ := eventually_atTop.mp (d.and e)
  refine ⟨K,c,max b 1,hk,hc,lt_max_of_lt_right zero_lt_one,?_⟩
  intro β hβ μ m
  obtain ⟨g,r⟩ := hb β ((le_max_left _ _).trans hβ)
  obtain ⟨P,a,s,f⟩ := g μ m
  have bp := zero_lt_one.trans_le ((le_max_right _ _).trans hβ)
  have ts := Cutoff.stationary_tail (p:=p) a s bp
  let := a.prob
  have i := (count_L2 (p:=p) a s bp).integrable (by norm_num)
  exact ⟨P,a,ts,r μ m.1 _ a ts,from_nine_three ts i f⟩

end SunHu

