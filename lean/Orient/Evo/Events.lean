import Orient.Evo.Initial
import Orient.Evo.Attempt
import Orient.Design.Timing

/-! Evaluation of the backwards event law at mass one and at events
of the original gas. This step precedes extension to a measure. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

def back (r : Run) (p : Period) (j : ℕ) (f : Test) : Test :=
  (List.range j).foldr (fun i h => install r p i (jump r p i h)) (install r p j f)

variable {r : Run} {j : ℕ} {p : Period}

lemma back_succ (r : Run) (p : Period) (i : ℕ) (f : Test) :
    back r p (i+1) f = back r p i (jump r p i (install r p (i+1) f)) := by
  rw [back,List.range_succ,List.foldr_append]
  rfl

lemma back_zero (r : Run) (p : Period) (j : ℕ) : back r p j 0 = 0 := by
  have i (k : ℕ) : install r p k 0 = 0 := by
    funext X c
    simp [install]
  have g (k : ℕ) : jump r p k 0 = 0 := by
    have a : attempt r p k 0 = 0 := by
      funext X c
      simp [attempt,integrate]
    have v (n : ℕ) : (attempt r p k)^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,a]
    funext X c
    simp [jump,v]
  induction j with
  | zero => exact i 0
  | succ j ih => rw [back_succ,i,g,ih]

structure Schedule (r : Run) (j : ℕ) (p : Period) : Prop where
  η : 0 < r.a.η
  hb : 1 < r.a.B
  β : 0 < r.a.β
  κ : 0 < r.a.κ
  gates : ∀ i ≤ j, Gates r i
  minL : ∀ i ≤ j, r.a.minL i ≤ p.L
  step : ∀ i < j, ∀ f, Constant r i p f 1 → Constant r i p (attempt r p i f) 1
  refill : ∀ i < j, ∀ ν D, r.refill i p ν D ≠ 0 → ∀ x ∈ D, x.1 ∈ p.domain

lemma Schedule.restrict (h : Schedule r (j+1) p) : Schedule r j p :=
  ⟨h.η,h.hb,h.β,h.κ,fun _ l => h.gates _ (Nat.le_succ_of_le l),
    fun _ l => h.minL _ (Nat.le_succ_of_le l),fun _ l => h.step _ (Nat.lt_succ_of_lt l),
    fun _ l => h.refill _ (Nat.lt_succ_of_lt l)⟩

lemma schedule {a : Params} {U : Correction} (v : a.Valid) (c : a.Cold)
    (av : Available a) (sp : (run a U).Spaced j) (hp : (run a U).reference j p)
    (g : ∀ i ≤ j, Gates (run a U) i) (four : ∀ i < j, (run a U).Four i) :
    Schedule (run a U) j p := by
  have w : a.Linit ≤ p.L ∧ ∀ i < j, a.radius i ≤ p.L := by
    rw [hp]
    exact av j _ (sp.1 j le_rfl).1
  have m (i : ℕ) (hi : i ≤ j) : a.minL i ≤ p.L := by
    cases i with
    | zero => exact w.1
    | succ i => exact w.2 i hi
  have η := v.2.2.1
  have b := v.2.2.2.2.2.2.2.2.2.2.2.2.1
  have k := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨η,b,c.1,k,g,m,?_,fun _ _ _ _ => refill_support a U⟩
  exact fun i l _ h => attempt_one c (w.2 i l) (m i l.le) (g i l.le) (four i l)
    (old_nonneg a U i p) (fun _ _ => refill_support a U) h

lemma back_one (s : Schedule r j p) {f : Test} (h : Constant r j p f 1)
    {X : Cloud} (hx : Before r 0 p X) (c : ℕ) : back r p j f X c = 1 := by
  induction j generalizing f with
  | zero =>
    exact install_const s.η (s.gates _ le_rfl) (s.minL _ le_rfl) hx (fun _ h' _ => h _ h' c)
  | succ i ih =>
    rw [back_succ]
    apply ih s.restrict
    apply jump_one s.β s.κ (s.step i (Nat.lt_succ_self _))
    exact fun Y hy n => install_const s.η (s.gates _ le_rfl) (s.minL _ le_rfl)
      (next_before s.hb hy) (fun _ h' _ => h _ h' n)

lemma plain_before {S : Config} (h : distinct p r.a.η S) : Before r 0 p (plain S p) := by
  refine ⟨⟨(plain_sep _ _ _).mpr h,?_⟩,?_⟩
  · intro x hx
    obtain ⟨d,e⟩ := (plain_mem _ _ _).mp hx
    exact ⟨d.2,by simp [e]⟩
  intro x hx
  simp [(plain_mem _ _ _).mp hx |>.2]

theorem law_fst (s : Schedule r j p) (init : InitialLaw r.a p (initial r p))
    (B : Set Config) (hB : MeasurableSet B) :
    law r j p (Prod.fst ⁻¹' B) = p.gas r.a.w.m r.a.w.n r.a.β r.a.μ B := by
  rw [← init.2.1,Measure.map_apply (p.lift_measurable.comp measurable_fst) hB,
    ← lintegral_indicator_one ((p.lift_measurable.comp measurable_fst) hB)]
  apply lintegral_congr_ae
  filter_upwards [init.2.2.1] with z hz
  let f : Test := fun X c => (Prod.fst ⁻¹' B : Set Output).indicator (fun _ => (1:ℝ≥0∞))
    (p.lift z.1,p.lift (points X),c,decide (r.bad j p X))
  change back r p j f (plain z.2 p) _ = _
  by_cases h : p.lift z.1 ∈ B
  · rw [indicator_of_mem (show z ∈ (p.lift ∘ Prod.fst) ⁻¹' B from h)]
    exact back_one s (f := f) (fun _ _ _ => by simp [f,Set.indicator,h]) (plain_before hz.2) _
  have e : f = 0 := by
    funext X c
    simp [f,Set.indicator,h]
  rw [e,back_zero,indicator_of_notMem (show z ∉ (p.lift ∘ Prod.fst) ⁻¹' B from h)]
  rfl

theorem law_one (s : Schedule r j p) (init : InitialLaw r.a p (initial r p)) :
    law r j p univ = 1 := by
  have := init.1
  rw [← preimage_univ (f := (Prod.fst : Output → Config)),law_fst s init _ MeasurableSet.univ,
    ← init.2.1,Measure.map_apply (p.lift_measurable.comp measurable_fst) MeasurableSet.univ,
    preimage_univ,measure_univ]

def Realized (r : Run) (j : ℕ) (p : Period) :=
  ∃ P : Measure Output, ∀ B, MeasurableSet B → P B = law r j p B

theorem paths_apply (h : Realized r j p) {B} (hb : MeasurableSet B) :
    paths r j p B = law r j p B := by
  unfold Realized at h
  simp only [paths,h,↓reduceDIte]
  exact h.choose_spec B hb

theorem paths_fst (s : Schedule r j p) (init : InitialLaw r.a p (initial r p))
    (h : Realized r j p) : IsProbabilityMeasure (paths r j p) ∧
      (paths r j p).map Prod.fst = p.gas r.a.w.m r.a.w.n r.a.β r.a.μ := by
  refine ⟨⟨(paths_apply h MeasurableSet.univ).trans (law_one s init)⟩,?_⟩
  exact Measure.ext fun B hB => (Measure.map_apply measurable_fst hB).trans
    ((paths_apply h (measurable_fst hB)).trans (law_fst s init _ hB))

end Orient.Evo
