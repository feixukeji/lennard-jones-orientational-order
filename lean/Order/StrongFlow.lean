import Order.SectorOperator
import Order.SectorPartials
import Order.StrongFlowRemainder
import Order.StrongFlowLog
import Order.StrongFlowMixed

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

def rateField (r : Run) (j : ℕ) (t : ℝ) : Correction
  | some p, X => rate r j p X t (r.flow j t)
  | none, _ => 0

def strongFlow (r : Run) (j : ℕ) (p : Period) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
    (∀ i l, i ≠ l → r.a.η < sepDist p (x i) (x l)) →
    (∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j) →
    ∀ l : List (Op k), l.length ≤ 7 → ∀ t ∈ Icc (0:ℝ) 1,
      let F := fun s => mixed l (sector p (r.flow j s) σ) x Finset.univ
      let G := mixed l (sector p (rateField r j t) σ) x Finset.univ
      HasDerivWithinAt F G (Icc 0 1) t ∧ |G| ≤ K

open StrongFlow SectorSpace in
theorem strong_flow {r : Run} {j : ℕ} {p : Period} (hη : 0 < r.a.η)
    (cold : r.a.Cold) (hi : r.Input j) (lo : r.a.minL j ≤ r.a.radius j)
    (hc : Central r j p) (inflow : r.Inflow j)
    (sol : solves r j (r.flow j)) (hp : r.a.radius j ≤ p.L)
    (centres : ∀ V, solves r j V → Centres r j p V)
    {B : ℝ → (Cloud → ℝ) → Cloud → ℝ} (act : boundedAction r j p B) :
    strongFlow r j p := by
  obtain ⟨_, w, init, pos, ⟨M, bound⟩, rem⟩ := represented act
  let b := fun t => B t (w t)
  have approx : Remainder r j p w b := rem
  have eq := identify hη cold hi lo hc inflow sol hp centres act init pos bound approx
  obtain ⟨C, _, estimate⟩ := act.2.2
  have db (t) (ht : t ∈ time) : sectorBound r j p (b t) (C*M) :=
    (estimate _ _ (bound t ht) t ht).1
  let L := max 1 (logBound (max M (C*M)) 6)
  have full : StrongFlow.Full r j p L (fun t => r.flow j t - r.U j) (rateField r j) := by
    intro k σ hσ
    have jets := approx.track bound db hσ
    have one : AboveOne (domain r p k) (fun t => readSector p σ (w t)) :=
      fun t ht _ _ => pos t ht _
    have log := Track.log (n := 6) jets one
    refine (log.enlarge (le_max_right 1 _)).congr (domain_open r p k) ?_ ?_
    · intro t ht x hx
      exact (eq t ht _ (SectorPartials.cloud_valid hx hσ)).1
    intro t ht x hx
    exact (eq t ht _ (SectorPartials.cloud_valid hx hσ)).2.trans (div_eq_mul_inv ..)
  have le : 1 ≤ L := le_max_left _ _
  refine ⟨2^7*L, one_le_mul_of_one_le_of_one_le (by norm_num) le, ?_⟩
  intro k x σ hx hσ l hl t ht
  exact full.derivative (zero_le_one.trans le) sol hp (x := x) (σ := σ) hx hσ l hl ht

end Orient.Evo
