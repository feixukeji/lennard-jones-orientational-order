import Order.SectorOperator
import Orient.Evo.Value

/-! Identify the represented positive evolution with the prescribed solution
at one period. No condition on the flow at invalid clouds is needed. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.StrongFlow
open Concrete

abbrev time := Icc (0:ℝ) 1

variable {r : Run} {j : ℕ} {p : Period} {M : ℝ} {w b : ℝ → Cloud → ℝ}
  {B : ℝ → (Cloud → ℝ) → Cloud → ℝ}

def Remainder (r : Run) (j : ℕ) (p : Period) (w b : ℝ → Cloud → ℝ) :=
  ∀ t ∈ time, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[time] t,
    sectorBound r j p (w s - w t - (s-t) • b t) (ε*|s-t|)

lemma Remainder.at_cloud (h : Remainder r j p w b) {t : ℝ} (ht : t ∈ time) (X : Cloud) :
    HasDerivWithinAt (fun s => w s X) (b t X) time t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h t ht ε hε] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hs.1 X

private def replace (r : Run) (j : ℕ) (p : Period) (w : ℝ → Cloud → ℝ)
    (t : ℝ) : Correction :=
  Function.update (r.flow j t) (some p) (fun X => r.U j p X + Real.log (w t X))

private lemma at_period (r : Run) (j : ℕ) (p : Period) (w : ℝ → Cloud → ℝ) (t : ℝ)
    (X : Cloud) : replace r j p w t p X = r.U j p X + Real.log (w t X) := by
  simp [replace]

private lemma at_other {q : Period} (ne : q ≠ p) (r : Run) (j : ℕ) (w : ℝ → Cloud → ℝ)
    (t : ℝ) : replace r j p w t q = r.flow j t q :=
  Function.update_of_ne (by simpa using ne : some q ≠ some p) _ _

private lemma replace_solves (hη : 0 < r.a.η) (hi : r.Input j)
    (hp : r.a.minL j ≤ p.L) (sol : solves r j (r.flow j))
    (act : boundedAction r j p B) (init : w 0 = 1)
    (pos : ∀ t ∈ time, ∀ X, 1 ≤ w t X)
    (bound : ∀ t ∈ time, sectorBound r j p (w t) M)
    (rem : Remainder r j p w (fun t => B t (w t))) :
    solves r j (replace r j p w) := by
  constructor
  · funext q X
    by_cases e : q = some p
    · subst q
      simp [at_period, init]
    simp only [replace, Function.update_of_ne e, sol.1]
  intro q hq
  by_cases e : q = p
  case neg =>
    simp only [sector, Run.incoming, at_other e]
    exact sol.2 q hq
  subst q
  have z (t) (ht : t ∈ time) (X) : 0 < w t X := zero_lt_one.trans_le (pos t ht X)
  obtain ⟨reg, _, op⟩ := hi.1 j le_rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, _, pack⟩ := card_bound p hη
    have o : opBound r.a.η (r.a.minL j) (r.U j) 1 (r.a.budget j) false := by
      rintro (_|q) hq
      · contradiction
      exact op 1 le_rfl (by decide) q hq
    refine ⟨N*|r.a.budget j| + M, fun t ht X hx => ?_⟩
    have dom := fun x h => (hx.2 x h).1
    have u := correction_bound hp o (reg.1 p) hx.1 dom
    rw [at_period]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · exact u.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pack X hx.1 dom) (abs_nonneg _)))
    rw [abs_of_nonneg (Real.log_nonneg (pos t ht X))]
    exact (Real.log_le_sub_one_of_pos (z t ht X)).trans
      ((sub_le_self _ zero_le_one).trans ((le_abs_self _).trans ((bound t ht).1 X)))
  · intro t ht k x σ hx hσ
    have u := reg.2.2 p (by intro q e; cases e; exact hp) k x σ hx
    simp only [sector, at_period]
    exact u.add (((bound t ht).2 k x σ hx hσ).1.log (z t ht _).ne')
  intro t ht X hx
  have eq := act.2.1 t ht _ _ (bound t ht) (fun Y => (z t ht Y).le) X
  rw [ite_eq_left hx, conjugate (V := replace r j p w t) (z t ht)
    (at_period r j p w t)] at eq
  have d := ((rem.at_cloud ht X).log (z t ht X).ne').const_add (r.U j p X)
  rw [eq, mul_div_cancel_left₀ _ (z t ht X).ne'] at d
  simp only [at_period]
  exact d

theorem identify (hη : 0 < r.a.η) (cold : r.a.Cold) (hi : r.Input j)
    (lo : r.a.minL j ≤ r.a.radius j) (hc : Central r j p) (inflow : r.Inflow j)
    (sol : solves r j (r.flow j)) (hp : r.a.radius j ≤ p.L)
    (centres : ∀ V, solves r j V → Centres r j p V)
    (act : boundedAction r j p B) (init : w 0 = 1)
    (pos : ∀ t ∈ time, ∀ X, 1 ≤ w t X)
    (bound : ∀ t ∈ time, sectorBound r j p (w t) M)
    (rem : Remainder r j p w (fun t => B t (w t))) :
    ∀ t ∈ time, ∀ X, r.sectorOK j p X →
      r.flow j t p X - r.U j p X = Real.log (w t X) ∧
      rate r j p X t (r.flow j t) = B t (w t) X / w t X := by
  have v := replace_solves hη hi (lo.trans hp) sol act init pos bound rem
  have eq (t) (ht : t ∈ time) (X) (hx : r.sectorOK j p X) :
      r.flow j t p X - r.U j p X = Real.log (w t X) := by
    rw [solution_unique cold hc inflow sol v hp (centres _ sol) (centres _ v) hx ht,
      at_period, add_sub_cancel_left]
  intro t ht X hx
  refine ⟨eq t ht X hx, ?_⟩
  have d := ((sol.2 p hp).2.2 t ht X hx).sub_const (r.U j p X)
  have log := (rem.at_cloud ht X).log (zero_lt_one.trans_le (pos t ht X)).ne'
  have same : HasDerivWithinAt (fun u => Real.log (w u X))
      (rate r j p X t (r.flow j t)) time t :=
    d.congr_of_mem (fun u hu => (eq u hu X hx).symm) ht
  exact (same.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
    (log.derivWithin (uniqueDiffOn_Icc_zero_one t ht))

end Orient.Evo.StrongFlow
