import Order.RingPayment
import Order.PriceFibre

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec

def bandError (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (u : ℕ × Plane) :=
  ∑ z ∈ Y, if z.1 ∈ band p (step r j u.1) u.2 then errorAt r j p Y z.1 else 0

def vacant (r : Run) (j : ℕ) (p : Period) (X : Cloud) (u : ℕ × Plane) :=
  ∃ w : Plane, 8*step r j u.1 ≤ sepDist p u.2 w ∧
    sepDist p u.2 w ≤ 110000*step r j u.1 ∧ ∀ a ∈ X, 4*r.spacing j ≤ sepDist p w a.1

def ringLoss (r : Run) (j : ℕ) (p : Period) (X Y : Cloud) (u : ℕ × Plane) :=
  bandError r j p Y u + if vacant r j p X u then 1 else 0

lemma band_nn (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (u : ℕ × Plane) :
    0 ≤ bandError r j p Y u :=
  sum_nonneg fun _ _ => by split; exact Fibre.error_nonneg ..; exact le_rfl

lemma band_total {r : Run} {j : ℕ} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}
    (net : Hierarchy p (step r j) (active r j p X) N) (Y : Cloud) :
    ∑ u ∈ allRings r j p X N, bandError r j p Y u ≤
      deviation p (r.spacing j) r.a.analytic Y + failed p (r.spacing j) r.a.analytic Y := by
  unfold bandError
  rw [← errors,sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_of_le_one_left (Fibre.error_nonneg ..) (Nat.cast_le_one.mpr ?_)
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨mu,hu⟩ := mem_filter.mp hu
  obtain ⟨mv,hv⟩ := mem_filter.mp hv
  by_contra ne
  exact Set.disjoint_left.mp (net.disjoint (mem_filter.mp (in_rings.mp mu).2).1
    (mem_filter.mp (in_rings.mp mv).2).1 ne) hu hv

lemma centre_fixed {r : Run} {j : ℕ} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}
    (hx : r.admissible j p X) (net : Hierarchy p (step r j) (active r j p X) N)
    {u : ℕ × Plane} (h : u ∈ allRings r j p X N) :
    u.2 ∈ Concrete.Code.fixed r j p X := by
  have act := (net.net u.1).sub (mem_filter.mp (mem_filter.mp (in_rings.mp h).2).1).1
  rcases mem_union.mp act with fail | mark
  · exact Concrete.Code.failures_subset hx fail
  obtain ⟨d,hd,eq⟩ := mem_image.mp mark
  exact eq ▸ Concrete.Code.selected_fixed (mem_filter.mp hd).1

end Orient.Rec
