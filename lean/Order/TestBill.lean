import Order.WallBalance
import Order.ColourWeight
import Order.RecordPrice

/-! The log mass estimate for a further conditioning. A deleted wall
is paid using its actual value at the input; a repetition in the list
is deleted only at the specified index. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

lemma test_bill {r : Run} {j : ℕ} {B : Book} {p : Period} {X : Cloud}
    {N : ℕ → Finset Plane} {b : Record} {Q : Measure b.Space} {H t : ℝ}
    (prob : IsProbabilityMeasure Q)
    (count : b.fixed + b.free = X.card)
    (il : Integrable (fun x => log (colourWeight B r (precision r.a) j p b x)) Q)
    (iv : Integrable (fun x => r.smooth j p (b.placed p x)) Q) :
    let y := ∫ x, x ∂Q
    let L := B.walls r j p b y
    ∀ skip : Finset (Fin L.length),
    let cost := ∫⁻ x, ∑ i ∈ skipᶜ, L.get i x ∂Q
    let d := testReserve r j p X N (b.placed p y) skip.card
    (cost ≠ ⊤ →
      r.a.β*r.a.μ*X.card + H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - cost.toReal +
        d ≤ recordLog r j p X b) →
    (∀ᵐ x ∂Q, ∃ u : ℝ,
      (∀ i : Fin L.length, L.get i x ≠ ⊤) ∧
      log (colourWeight B r (precision r.a) j p b x) + u + (∑ i : Fin L.length, (L.get i x).toReal) ≤
        r.a.β*r.a.μ*(b.fixed+b.free:ℕ) + r.smooth j p (b.placed p x) + b.selected.card ∧
      t ≤ d + u + (∑ i ∈ skip, (L.get i x).toReal)) →
    H + (∫ x, log (colourWeight B r (precision r.a) j p b x) ∂Q) ≤
      recordLog r j p X b + b.selected.card - t := by
  intro y L skip cost d bill point
  let A := r.a.β*r.a.μ*X.card + b.selected.card - t + d
  have cut := wall_balance il iv L skip A (by
    filter_upwards [point] with x hx
    obtain ⟨u,fin,cap,pay⟩ := hx
    rw [count,← sum_add_sum_compl skip] at cap
    refine ⟨fin,?_⟩
    unfold A
    linarith only [cap,pay])
  obtain ⟨finite,bound⟩ := cut
  specialize bill finite
  unfold A at bound
  dsimp only [cost] at bill
  linarith only [bill,bound]

private lemma allowance {c k z u w : ℝ} (hc : 16 ≤ c) (hk : 0 ≤ k) (hu : 0 ≤ u) (h : u ≤ w) :
    z - c*(k+w) + u ≤ z - 16*k := by
  linarith only [hu,h,mul_le_mul_of_nonneg_right hc (add_nonneg hk (hu.trans h))]

lemma selection_allowance {r : Run} {j : ℕ} {p : Period} {X : Cloud} {b : Record}
    (hc : 16 ≤ r.a.C) (same : b.selected = selections r j p X) :
    recordLog r j p X b + b.selected.card ≤ rareLog r j - b.word.length - 16*b.fixed := by
  unfold recordLog
  refine allowance (w := W r j p X) hc (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
  let d := failed p (r.spacing j) (r.a.tol j) X
  rw [same]
  refine (le_add_of_nonneg_left (Nat.cast_nonneg d)).trans ?_
  exact Record.W_lower (encode r 1 j p X) d

end Orient.Rec
