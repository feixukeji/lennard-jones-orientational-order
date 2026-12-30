import SunHu.Original
import SunHu.Witness

/-! Unconditional existence of stationary Gibbs states with all
local moments. No assertion of orientational order in mere existence. -/
open LJ LJ.Local LJ.LowStatement SunHu.Spec MeasureTheory Filter Topology
noncomputable section
namespace SunHu.Period

def sequence (p : Powers) (β μ : ℝ) {R : ℕ → ℝ} (r : ∀ j, 40 ≤ R j) :=
  fun j => gas p (show 0 < R j by linarith [r j]) β μ

theorem sequence_stationary (p : Powers) {β : ℝ} (bp : 0 < β) (μ : ℝ)
    {R : ℕ → ℝ} (r : ∀ j, 40 ≤ R j) (j : ℕ) : Stationary (sequence p β μ r j) :=
  stationary p _ β μ bp

theorem large_period (p : Powers) {β : ℝ} (bp : 0 < β) (μ : ℝ)
    {R : ℕ → ℝ} (r : ∀ j, 40 ≤ R j) (t : Tendsto R atTop atTop) :
    let Q := sequence p β μ r
    Uniform Q (fun X => N X^2) ∧ Comparison Q p β μ ∧
      ∃ (φ : ℕ → ℕ) (P : Measure Config), StrictMono φ ∧ GibbsState p.m p.n β μ P ∧
        Stationary P ∧ LocalLimit (Q ∘ φ) P := by
  intro Q
  let c := fun j => rhombus (show 0 < R j by linarith [r j])
  have a : ∀ j, InCell p β μ (c j) (Q j) := fun j => in_cell p _ β μ bp
  exact gas_limit a (sequence_stationary p bp μ r) r t bp

theorem exists_state (p : Powers) {β : ℝ} (bp : 0 < β) (μ : ℝ) :
    ∃ P : Measure Config, GibbsState p.m p.n β μ P ∧ Stationary P ∧
      BorelDLR p β μ P ∧ Moments.All P ∧ AbsoluteField p P ∧ TailStationary P := by
  let R := fun j : ℕ => 40+(j:ℝ)
  have h (j) : 40 ≤ R j := by unfold R; simp
  have t : Tendsto R atTop atTop := tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  obtain ⟨_,_,_,P,_,g,s,_⟩ := large_period p bp μ h t
  exact ⟨P,g,s,bounded_dlr g s bp,Moments.local_moments g s bp,
    (Cutoff.root_decay g s bp).mono fun _ d z => (Cutoff.Decays.vsum _ d z).abs,
    Cutoff.stationary_tail g s bp⟩

def Inputs (p : Powers) (q β μ : ℝ) (a : Constants) :=
  StaticBound p q β μ a.C ∧
    ∃ (R : ℕ → ℝ) (r : ∀ j, 40 ≤ R j), Tendsto R atTop atTop ∧
      FiniteCouplings a (p.spacing μ) q β (sequence p β μ r)

theorem to_data {p : Powers} {β q μ : ℝ} {a : Constants} (bp : 0 < β)
    (i : Inputs p q β μ a) : GasData a p q β μ := by
  obtain ⟨_,_,r,t,f⟩ := i
  obtain ⟨m,c,_⟩ := large_period p bp μ r t
  exact ⟨_,sequence_stationary p bp μ r,m,c,f⟩

def Upstream : Prop :=
  ∀ (p : Powers) (lo hi : ℝ), p.e < lo → lo ≤ hi →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q ∈ Set.Ioc (0:ℝ) q₀,
      ∃ a : Constants, ∀ᶠ β : ℝ in atTop, ∀ μ ∈ Set.Icc lo hi, Inputs p q β μ a

theorem to_periods (input : Upstream) : PeriodHypotheses := by
  intro p lo hi gap ord
  obtain ⟨q₀,qpos,d⟩ := input p lo hi gap ord
  refine ⟨q₀,qpos,?_⟩
  intro q e
  obtain ⟨a,h⟩ := d q e
  refine ⟨a,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with β v bp μ u
  exact period_data bp (to_data bp (v μ u)) (v μ u).1

end SunHu.Period

