import Order.FlowIntegralExchange

/-! Identify the integral on all faces of the open sector, before
applying any mixed operation to the resulting equality. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

variable {r : Run} {j k : ℕ} {p : Period} {t K : ℝ} {σ : Fin k → Bits}
  {x y : Args k} {z : Plane}

lemma mixed_term_off (hz : z ∉ p.domain) (i : Index) (q : Sample (r.a.topBit j+1))
    (l : List (Op k)) (B : Finset (Fin k)) :
    mixed l (term r j p t x σ i (z,q)) y B = 0 := by
  have off : term r j p t x σ i (z,q) = fun _ _ => 0 := by
    funext v A
    unfold term entry
    split
    · simp only [Action.motion, integrand, ite_eq_right hz]
    rfl
  rw [off]
  simpa only [zero_mul] using MixedExp.scale 0 (fun _ _ => 0) l y B

lemma atCentre_off (hz : z ∉ p.domain) (l : List (Op k)) :
    atCentre r j p t x σ l z = 0 := by
  simp only [atCentre, mixed_term_off hz, integral_zero, Finset.sum_const_zero]

namespace Exchange

def EmptyMass (r : Run) (j : ℕ) (p : Period) (t : ℝ) :=
  ∀ z ∈ p.domain, ∀ Y, r.sectorOK j p Y →
    let ν := reference (r.a.topBit j+1) p.domain
    let G := fun i (q : Sample (r.a.topBit j+1)) => charge r j p t z Y i [] (cloud q)
    (∀ i, Integrable (G i) ν) ∧
      (∑ i ∈ indices r j Y, ∫ q, G i q ∂ν) = (r.incoming j p z t Y [] (r.flow j t)).toReal

private lemma sum_at (η : 0 < r.a.η) (hx : x ∈ SectorSpace.domain r p k)
    (hy : y ∈ SectorSpace.domain r p k) (col : SectorSpace.coloured r j σ)
    (mass : EmptyMass r j p t) (hz : z ∈ p.domain) (B : Finset (Fin k))
    (int : ∀ i, Integrable (fun q => term r j p t x σ i (z,q) y B)
      (reference (r.a.topBit j+1) p.domain)) :
    (∑ i ∈ indices r j (sites p σ x Finset.univ), slice r j p t x σ [] y B i z) =
      (r.incoming j p z t (sites p σ y B) [] (r.flow j t)).toReal := by
  have inj := SectorPartials.distinct η hx
  have sub := sites_sub p x σ B
  have ready := (record_ready inj (SectorPartials.distinct η hy) σ).sub sub
  obtain ⟨ints, eq⟩ := mass z hz _ (sites_ok hy col B)
  unfold slice
  simp only [mixed]
  rw [← eq, ← integral_finsetSum _ (fun i _ => ints i),
    ← integral_finsetSum _ (fun i _ => int i)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have e := entry_sum (r := r) (j := j) ready sub t hz q
  rw [sites_move inj σ y B] at e
  exact e

theorem rate_eq (η : 0 < r.a.η) (hx : x ∈ SectorSpace.domain r p k)
    (col : SectorSpace.coloured r j σ) (nn : 0 ≤ K)
    (terms : Action.Average.Terms r j p (integrand r j p t) K)
    (mass : EmptyMass r j p t) (hy : y ∈ SectorSpace.domain r p k) (B : Finset (Fin k)) :
    sector p (rateField r j t) σ y B = total r j p t x σ y B / (r.a.R j:ℝ)^2 := by
  obtain ⟨int, _, eq⟩ := exchange η hx col nn terms [] (by simp) hy B
  change rate r j p (sites p σ y B) t (r.flow j t) = _
  rw [rate]
  refine congrArg (· / (r.a.R j:ℝ)^2) (Eq.trans ?_ eq.symm)
  exact setIntegral_congr_fun p.domain_measurable fun z hz =>
    (sum_at η hx hy col mass hz B (int z)).symm

end Exchange
end Orient.Evo.Flow
