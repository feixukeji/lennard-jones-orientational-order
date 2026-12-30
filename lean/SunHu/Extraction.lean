import SunHu.Envelope

/-! The conditional comparison also gives compactness. The local
limit and its law need not be part of the data in the reduction. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal
noncomputable section
namespace SunHu.Spec

variable {p : Powers} {β μ : ℝ} {Q : ℕ → Measure Config}

theorem first_uniform (s : ∀ j, Stationary (Q j)) (m : Uniform Q (fun X => N X^2)) :
    Uniform Q N := by
  obtain ⟨C,h⟩ := m
  refine ⟨1+C,?_⟩
  intro j
  let := (s j).prob
  obtain ⟨i,b⟩ := h j
  have t := ((memLp_two_iff_integrable_sq meas_N.aestronglyMeasurable).mpr i).integrable
    (by norm_num)
  have a : (∫ X, N X ∂Q j) ≤ ∫ X, 1+N X^2 ∂Q j :=
    integral_mono t ((integrable_const 1).add i) (fun X => by
      change N X ≤ 1+N X^2
      nlinarith [sq_nonneg (N X-1)])
  rw [integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul] at a
  exact ⟨t,by linarith⟩

theorem uniform_field_mean (s : ∀ j, Stationary (Q j)) (m : Uniform Q N) (p : Powers) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, Integrable (tailSum p) (Q j) ∧ (∫ X, tailSum p X ∂Q j) ≤ M := by
  obtain ⟨C,h⟩ := m
  let b := C*(∫ x, dcy p.n x)
  refine ⟨max 1 b,lt_max_of_lt_left zero_lt_one,?_⟩
  intro j
  obtain ⟨i,e⟩ := weighted_integral (s j) (h j).1 p
  rw [e]
  exact ⟨i,le_max_of_le_right (mul_le_mul_of_nonneg_right (h j).2
    (integral_nonneg (fun x => (dcy_pos _ _).le)))⟩

theorem bounded_integral {P : Measure Config} [IsProbabilityMeasure P]
    {f g : Config → ℝ} {M C : ℝ} (a : 0 < M) (c : 0 ≤ C)
    (m : Measurable f) (u : ∀ X, |f X| ≤ 1)
    (i : Integrable g P) (v : ∀ X, 0 ≤ g X)
    (b : ∀ᵐ X ∂P, g X ≤ M → f X ≤ C) :
    (∫ X, f X ∂P) ≤ C + (∫ X, g X ∂P)/M := by
  have j : Integrable f P := (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
    (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact u X)
  have e : (∫ X, f X ∂P) ≤ ∫ X, C + g X/M ∂P := by
    apply integral_mono_ae j ((integrable_const _).add (i.div_const _))
    filter_upwards [b] with X h
    change f X ≤ C+g X/M
    rcases le_total (g X) M with t|t
    · exact le_add_of_le_of_nonneg (h t) (div_nonneg (v _) a.le)
    · exact ((le_abs_self _).trans (u X)).trans
        (le_add_of_nonneg_of_le c ((one_le_div a).mpr t))
  rw [integral_add (integrable_const C) (i.div_const M),integral_const,
    probReal_univ,one_smul,integral_div] at e
  exact e

theorem trimmed_event (n : ℕ) {A : Set Config} (m : MeasurableSet A) :
    (fun X => trim X n) ⁻¹' A ∈ cylinders := by
  refine ⟨trim_meas n m,n,?_⟩
  intro X Y e
  have t : trim X n = trim Y n := by
    apply Config.ext'
    ext x
    simp only [trim,Config.inn_carrier,mem_inter_iff,mem_closedBall_zero_iff]
    by_cases h : ‖x‖ ≤ n
    · rw [e x h]
    · simp [h]
  rw [mem_preimage,mem_preimage,t]

theorem controlled (s : ∀ j, Stationary (Q j)) (m : Uniform Q N)
    (hb : 0 < β) (c : Comparison Q p β μ) : Controlled Q := by
  intro n ε ep
  obtain ⟨M,mp,mean⟩ := uniform_field_mean s m p
  let δ := (ε:ℝ)/2
  have dp : 0 < δ := half_pos (show 0 < (ε:ℝ) from ep)
  let U := M/δ
  have up := div_pos mp dp
  obtain ⟨W,z,L,lp,e,inc⟩ := container (R:=(n:ℝ)+1) (by positivity)
  rw [e] at inc
  obtain ⟨ν,fin,env⟩ := kernel_bound p lp hb μ U (n:=n)
    ((Metric.closedBall_subset_closedBall (by linarith : (n:ℝ) ≤ n+1)).trans inc)
  refine ⟨ν,fin,?_⟩
  intro A a
  let B := (fun X => trim X n) ⁻¹' A
  obtain ⟨H,k⟩ := (c z L lp B (trimmed_event n a) δ dp).exists
  filter_upwards [k] with j bound
  let := (s j).prob
  have nn (X) : 0 ≤ tailSum p X := tsum_nonneg fun y => (dcy_pos _ _).le
  have m₁ : Measurable (truncated p β μ (Local.square z L) B H) :=
    (prob_meas p β μ (measurableSet_square _ _) (trim_meas n a)).comp (trim_meas H)
  have i := bounded_integral up (measureReal_nonneg (μ:=ν) (s:=A)) m₁
    (fun X => prob_le _ _ _ _ _ _) (mean j).1 nn
    ((decay_stationary (s j) (by obtain ⟨_,t⟩ := m; exact (t j).1) p).mono
      fun X d r => env _ a X d r H)
  have t : (∫ X, tailSum p X ∂Q j)/U ≤ δ := by
    rw [div_le_iff₀ up,show δ*U=M by unfold U; field_simp]
    exact (mean j).2
  unfold U at t
  have b : (Q j).real B ≤ ν.real A + (ε:ℝ) := by
    have f := (abs_le.mp bound).2
    linarith [show (ε:ℝ) = 2*δ by unfold δ; ring]
  have v := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_add measureReal_nonneg (by positivity),
    measureReal_def,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_coe_nnreal] at v
  rw [Measure.map_apply (trim_meas n) a]
  exact v




theorem Comparison.subsequence (c : Comparison Q p β μ) {φ : ℕ → ℕ}
    (t : StrictMono φ) : Comparison (Q ∘ φ) p β μ := by
  intro z L l A m ε e
  exact (c z L l A m ε e).mono fun _ h => t.tendsto_atTop.eventually h

theorem Uniform.subsequence {f : Config → ℝ} (m : Uniform Q f) (φ : ℕ → ℕ) :
    Uniform (Q ∘ φ) f := by
  obtain ⟨C,g⟩ := m
  exact ⟨C,fun j => g (φ j)⟩

theorem extract_gibbs (s : ∀ j, Stationary (Q j)) (m : Uniform Q (fun X => N X^2))
    (hb : 0 < β) (c : Comparison Q p β μ) :
    ∃ (φ : ℕ → ℕ) (P : Measure Config), StrictMono φ ∧ GibbsState p.m p.n β μ P ∧
      Stationary P ∧ LocalLimit (Q ∘ φ) P := by
  let : ∀ j, IsProbabilityMeasure (Q j) := fun j => (s j).prob
  obtain ⟨φ,P,l,r,lim⟩ := extract (controlled s (first_uniform s m) hb c)
  obtain ⟨g,t⟩ := lim.gibbs_limit (fun j => s (φ j)) hb (m.subsequence φ) (c.subsequence l)
  exact ⟨φ,P,l,g,t,lim⟩

end SunHu.Spec

namespace SunHu
theorem FiniteCouplings.subsequence {a : Constants} {l q β : ℝ} {Q : ℕ → Measure Config}
    (h : FiniteCouplings a l q β Q) {φ : ℕ → ℕ} (m : StrictMono φ) :
    FiniteCouplings a l q β (Q ∘ φ) := by
  filter_upwards [h] with s k
  obtain ⟨T,b,e⟩ := k
  refine ⟨T ∘ φ,fun i => b (φ i),?_⟩
  filter_upwards [m.tendsto_atTop.eventually e] with j r
  obtain ⟨n,hn,g⟩ := r
  exact ⟨n,(m.id_le j).trans hn,g⟩

def StaticBound (p : Powers) (q β μ C : ℝ) :=
  ∀ P : Measure Config, GibbsState p.m p.n β μ P → Stationary P →
    (∫ X, strain (p.spacing μ) q X ∂P) ≤ C/β

def GasData (a : Constants) (p : Powers) (q β μ : ℝ) :=
  ∃ Q : ℕ → Measure Config, (∀ j, Stationary (Q j)) ∧ Spec.Uniform Q (fun X => N X^2) ∧
    Spec.Comparison Q p β μ ∧ FiniteCouplings a (p.spacing μ) q β Q

theorem period_data {a : Constants} {p : Powers} {q β μ : ℝ}
    (hb : 0 < β) (data : GasData a p q β μ) (sh : StaticBound p q β μ a.C) :
    ∃ (Q : ℕ → Measure Config) (P : Measure Config),
      IsProbabilityMeasure P ∧ (∀ j, Stationary (Q j)) ∧
      Spec.Uniform Q (fun X => N X^2) ∧
      Spec.LocalLimit Q P ∧ Spec.Comparison Q p β μ ∧
      FiniteCouplings a (p.spacing μ) q β Q ∧
      (GibbsState p.m p.n β μ P → Stationary P →
        (∫ X, strain (p.spacing μ) q X ∂P) ≤ a.C/β) := by
  obtain ⟨Q,s,m,c,f⟩ := data
  obtain ⟨φ,P,l,g,_,lim⟩ := Spec.extract_gibbs s m hb c
  exact ⟨Q ∘ φ,P,g.prob,fun i => s (φ i),m.subsequence φ,lim,c.subsequence l,
    f.subsequence l,sh P⟩

end SunHu

