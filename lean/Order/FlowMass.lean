import Order.FlowMassMeasurable
import Order.FlowMassSum

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet

theorem flow_mass (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → (run a U).Inflow j →
      let r := run a U
      solves r j (r.flow j) → ∀ p : Period, a.radius j ≤ p.L → coefficientBounds r j p →
      ∀ t ∈ Icc (0:ℝ) 1,
      (∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (o : Fin 1 → Op k),
        allowed a.η p x o →
        |mixed (List.ofFn o) (sector p (r.flow j t - r.U j) σ) x Finset.univ| ≤
          2*(a.C*a.δ j*r.B₀ j) * tree p x o) →
      ∀ z ∈ p.domain, ∀ X Y, r.sectorOK j p X → Y ⊆ X →
      ∀ l : Swap.Word, l.length ≤ 7 → (∀ o ∈ l, Allowed Y o) →
      let μ := reference (a.topBit j+1) p.domain
      let F := fun i (q : Sample (a.topBit j+1)) => charge r j p t z Y i l (cloud q)
      (∀ i, Measurable (F i) ∧ Integrable (F i) μ) ∧
      (∑ i ∈ indices r j X, ∫ q, F i q ∂μ) ≤ Real.exp 2 * a.δ j ∧
      (l = [] → (∑ i ∈ indices r j X, ∫ q, F i q ∂μ) =
        (r.incoming j p z t Y [] (r.flow j t)).toReal) := by
  filter_upwards [change_size w,Low.fine_event w,Swap.local_scale w] with a size fine sc
  intro n v c U hu j hi inflow r sol p hp bound t ht first z hz X Y hx sub l len mem μ F
  have hy := Swap.sector_sub hx sub
  obtain ⟨one,_,_,_,low⟩ := Swap.period_bounds n sc hp
  have data : ActionMeasure.Data a U j p :=
    ⟨v,hi,Nat.cast_pos.mp (zero_lt_one.trans_le one),fine.1,low⟩
  have mv : Dyn.RealBorel (Dyn.masked r j p (r.flow j t p)) :=
    sector_borel (r := r) (j := j) (p := p) (w := r.flow j t p) v.2.2.1 fun k x σ sep col =>
      ((sol.2 p hp).2.1 t ht k x σ sep col).continuousAt
  have m : ∀ i, Measurable (F i) :=
    Mass.charge_meas (l := l) (t := t) data bound mv hy hz ht (len.trans (by decide)) mem
  have budget : Budgets r j := ⟨fun _ => rfl,rfl⟩
  have b := Mass.incoming_le (r := r) (j := j) (l := l) (t := t) n v c budget
    (central a U j p) (size n v c U hu)
    first inflow hp bound ht hz hy len mem
  obtain ⟨int,eq⟩ := Mass.sum_real (r := r) (j := j) (p := p) (t := t) (z := z) (l := l)
    sub m (b.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun i => ⟨m i,int i⟩,eq.trans_le (ENNReal.toReal_le_of_le_ofReal ?_ b),?_⟩
  · have := c.1
    have := c.2.1
    change 0 ≤ Real.exp 2 * a.δ j
    unfold Params.δ Params.polynomial
    positivity
  exact fun hl => eq.trans (by rw [hl])

end Orient.Evo.Flow
