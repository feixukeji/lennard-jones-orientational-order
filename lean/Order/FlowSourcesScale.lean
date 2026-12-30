import Order.FlowSourcesDefs

/-! Costs independent of the period and of the stage. The table chooses
`C` after the window and the separation parameter have been fixed. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow.Source
open Concrete

def treeCost := FlowTree.count * FlowTree.loss * (7 * Thin.Cluster.cost)

def discCost (a : Params) := 121 * ((200*K₀ a)^2 * Real.pi)

lemma treeCost_pos : 0 < treeCost := by
  have := FlowTree.count_one
  have := FlowTree.loss_pos
  have := Thin.Cluster.cost_pos
  unfold treeCost
  positivity

def Paid (a : Params) (P : ℝ) :=
  P * chargeCount * factor a * (discCost a + treeCost) ≤ a.C ∧
  P * chargeCount * (factor a)^7 * treeCost ≤ a.C

lemma paid (w : Window) (P : ℝ) : ∀ᶠ a in table w, Paid a P := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  let a := sample w q η L Ct ct 0 0 0
  filter_upwards [knobs_large (by decide : 23 < 26)
    (P * chargeCount * factor a * (discCost a + treeCost)),
    knobs_large (by decide : 23 < 26) (P * chargeCount * (factor a)^7 * treeCost)]
    with h first higher
  exact .of_forall fun _ _ _ => ⟨first.le, higher.le⟩

structure Scale (r : Run) (j : ℕ) (p : Period) (P : ℝ) : Prop where
  pn : 1 ≤ P
  dn : 0 ≤ r.a.δ j
  bn : 1 ≤ r.B₀ j
  rn : 1 ≤ (r.a.R j : ℝ)
  big : 4 < p.L
  fit : 2*nearRadius r.a j ≤ p.L
  pay : Paid r.a P

theorem scales (w : Window) (P : ℝ) (hn : 1 ≤ P) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, ∀ p : Period,
      a.radius j ≤ p.L → Scale (run a U) j p P := by
  filter_upwards [paid w P, FlowLocal.scales w] with a cost long
  intro num v c U j p hp
  have budget : Budgets (run a U) j := ⟨fun _ => rfl, rfl⟩
  have dn : 0 ≤ a.δ j := by
    have := c.1
    have := c.2.1
    unfold Params.δ Params.polynomial
    positivity
  have rn : 1 ≤ (a.R j:ℝ) := by nlinarith [num.span j, Nat.cast_nonneg (α := ℝ) j]
  have len : 1000*K₀ a*a.R j ≤ p.L :=
    (mul_le_mul_of_nonneg_right long.2 (Nat.cast_nonneg _)).trans hp
  have kn := Swap.K_large a
  have kr : 1 ≤ K₀ a*a.R j := one_le_mul_of_one_le_of_one_le kn rn
  refine ⟨hn, dn, (base_bounds v c budget).1, rn, by linarith only [kr, len], ?_, cost⟩
  change 2*(100*K₀ a*a.R j) ≤ p.L
  linarith only [kr, len]

variable {r : Run} {j : ℕ} {p : Period} {P : ℝ}

def massFactor (r : Run) (j : ℕ) (P : ℝ) := P * chargeCount * r.a.δ j

lemma Scale.mass_nn (h : Scale r j p P) : 0 ≤ massFactor r j P :=
  mul_nonneg (mul_nonneg (zero_le_one.trans h.pn) chargeCount_pos.le) h.dn

end Orient.Evo.Flow.Source
