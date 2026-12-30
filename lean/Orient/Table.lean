import Orient.Changes
import LJExp.Sharp

/-! Table 1. Iterated filters let independent blocks request a larger constant
or a smaller tolerance at the appropriate point in the order of choices.
The final β threshold is uniform in t and in the stage. -/
noncomputable section
open Filter Topology Set LJ LJ.Exp
namespace Orient

-- §2.3: μ endpoints strictly outside the given closed interval.
def endpoint (w : Window) (u : ℝ) :=
  if h : Gen.e w.m w.n < u then
    (exists_unique_t (show 2 < w.n by linarith [w.hn]) w.hm h).exists.choose else 1

-- Table 1: each successive entry can be taken arbitrarily large after its predecessors.
def knobs : ℕ → Filter (ℕ → ℝ)
  | 0 => pure 0
  | n+1 => (knobs n).bind fun h => map (fun x => Function.update h n x) atTop

theorem knobs_exists {n} {P : (ℕ → ℝ) → Prop} (h : ∀ᶠ f in knobs n, P f) : ∃ f, P f := by
  induction n generalizing P with
  | zero => exact ⟨0,h⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih (eventually_bind.mp h)
    exact hg.exists

theorem knobs_large {n i : ℕ} (hi : i < n) (x : ℝ) : ∀ᶠ h in knobs n, x < h i := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply eventually_bind.mpr
    by_cases e : i = n
    · exact .of_forall fun _ => eventually_map.mpr <| by simpa [e] using eventually_gt_atTop x
    filter_upwards [ih (by omega)] with h hh
    exact eventually_map.mpr (.of_forall fun _ => by simpa [e] using hh)

-- Table 1, rows 1–5. Reciprocal entries run down to zero from above.
def settings (w : Window) (η L Ct ct : ℝ) (h : ℕ → ℝ) : Setup :=
  { η, Linit := L, Cthin := Ct, cthin := ct
    tlo := endpoint w ((Gen.e w.m w.n + w.lo)/2), thi := endpoint w (w.hi+1)
    shortRange := ⌈h 0⌉₊, buffer := ⌈h 1⌉₊, analytic := (h 2)⁻¹
    pairTol := (h 3)⁻¹, cz := (h 4)⁻¹, ε := (h 5)⁻¹, deepFactor := h 6
    τ := (h 7)⁻¹, c₁ := (h 8)⁻¹, b := (h 9)⁻¹, normBudget := (h 10)⁻¹
    Lstar := h 11, Nstar := ⌈h 12⌉₊, C₁ := h 13, B := ⌈h 14⌉₊
    rateCost := h 15, c₀ := (h 16)⁻¹, c₃ := (h 17)⁻¹ }

-- Table 1, rows 5–6. κ follows λ, d follows both residual gains.
def sample (w : Window) (q η L Ct ct : ℝ) (h : ℕ → ℝ) (β t : ℝ) : Params :=
  { toSetup := settings w η L Ct ct h
    toRates := ⟨(h 18)⁻¹,(h 19)⁻¹,(h 20)⁻¹,(h 21)⁻¹,(h 22)⁻¹⟩
    w, q, β, t, C := h 23, c := (h 24)⁻¹, poly := ⌈h 25⌉₊ }

-- Table 1: the three thinning constants and t are universal, not selectable.
def table (w : Window) : Filter Params :=
  (𝓝[>] (0:ℝ)).bind fun q => (𝓝[>] (0:ℝ)).bind fun η =>
  (𝓟 (Ioi (0:ℝ))).bind fun L => (𝓟 (Ioi (0:ℝ))).bind fun Ct =>
  (𝓟 (Ioi (0:ℝ))).bind fun ct => (knobs 26).bind fun h =>
  atTop.bind fun β => map (sample w q η L Ct ct h β) (𝓟 {t | InWindow w t})

theorem table_iff {w} {P : Params → Prop} : (∀ᶠ a in table w, P a) ↔
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ L, 0 < L → ∀ Ct, 0 < Ct →
      ∀ ct, 0 < ct → ∀ᶠ h in knobs 26, ∀ᶠ β in atTop, ∀ t, InWindow w t →
        P (sample w q η L Ct ct h β t) := by
  simp only [table, eventually_bind, eventually_principal, eventually_map, mem_Ioi, mem_ofPred_eq]

end Orient
