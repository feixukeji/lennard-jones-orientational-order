import Order.FlowSourcesPrice

/-! A signed estimate for the integral of the actual differentiated
terms. The excess above the price is constant in the centre variable. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow.Source
open Concrete Swap.Jet Thin

def coefficient (r : Run) (j : ℕ) (p : Period) (P : ℝ) :=
  massFactor r j P * p.area / (r.a.R j:ℝ)^2

variable {r : Run} {j k : ℕ} {p : Period} {t P sign E : ℝ} {z : Plane}
  {x : Args k} {σ : Fin k → Bits} {l : List (Op k)}

lemma Scale.coefficient_nn (h : Scale r j p P) : 0 ≤ coefficient r j p P :=
  div_nonneg (mul_nonneg h.mass_nn p.area_pos.le) (sq_nonneg _)

def Formula (r : Run) (j : ℕ) (p : Period) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (l : List (Op k)) :=
  (∀ z : Plane, ∀ i : Index, Integrable
    (fun q => mixed l (term r j p t x σ i (z,q)) x Finset.univ)
    (reference (r.a.topBit j+1) p.domain)) ∧
  IntegrableOn (atCentre r j p t x σ l) p.domain ∧
  mixed l (sector p (rateField r j t) σ) x Finset.univ =
    (∫ z in p.domain, atCentre r j p t x σ l z) / (r.a.R j:ℝ)^2

private lemma centre (h : Scale r j p P) (mass : massControl r j p t z)
    (hx : x ∈ SectorSpace.domain r p k) (col : SectorSpace.coloured r j σ)
    (hl : legal l) (hi : l.length ≤ 7) (f : Formula r j p t x σ l)
    {T : ℝ} (tn : 0 ≤ T)
    (point : ∀ i : Index, ∀ q : Sample (r.a.topBit j+1),
      sign * mixed l (term r j p t x σ i (z,q)) x Finset.univ ≤
        P * cover r j p t z x σ l i (cloud q) * T) :
    sign * atCentre r j p t x σ l z ≤ massFactor r j P * T := by
  let μ := reference (r.a.topBit j+1) p.domain
  let I := indices r j (sites p σ x Finset.univ)
  let G (i : Index) (q : Sample (r.a.topBit j+1)) :=
    mixed l (term r j p t x σ i (z,q)) x Finset.univ
  let W (i : Index) (q : Sample (r.a.topBit j+1)) := cover r j p t z x σ l i (cloud q)
  obtain ⟨int, bound⟩ := cover_bound mass h.dn hx col hl hi
  have each (i : Index) : sign * (∫ q, G i q ∂μ) ≤ P * (∫ q, W i q ∂μ) * T := by
    have e := integral_mono ((f.1 z i).const_mul sign) (((int i).const_mul P).mul_const T)
      (point i)
    rw [integral_const_mul, integral_mul_const, integral_const_mul] at e
    exact e
  change sign * (∑ i ∈ I, ∫ q, G i q ∂μ) ≤ _
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, massFactor, mul_assoc P chargeCount]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (zero_le_one.trans h.pn)) tn

private lemma outer (h : Scale r j p P) {L : List Plane} (lo : 1 ≤ L.length)
    (hi : L.length ≤ 7) {g : Plane → ℝ} (ig : IntegrableOn g p.domain)
    (b : ∀ z ∈ p.domain, sign * g z ≤ massFactor r j P * (price r j p z L + E)) :
    sign * ((∫ z in p.domain, g z) / (r.a.R j:ℝ)^2) ≤
      coefficient r j p P * E + expense r j L.length * flowTree p L := by
  obtain ⟨it, pay⟩ := h.price_bound lo hi
  have ic := integrableOn_const (C := E) p.domain_lt_top.ne
  have e := setIntegral_mono_on (ig.const_mul sign) ((it.add ic).const_mul (massFactor r j P))
    p.domain_measurable b
  simp only [Pi.add_apply] at e
  rw [integral_const_mul, integral_const_mul, integral_add it ic, setIntegral_const,
    p.domain_real, smul_eq_mul, mul_add] at e
  let R := (r.a.R j:ℝ)^2
  have rp : 0 < R := pow_pos (zero_lt_one.trans_le h.rn) _
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (e.trans (add_le_add_left pay _)) rp.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ rp.ne', add_comm]
  unfold coefficient
  ring

theorem signed (h : Scale r j p P) (mass : ∀ z ∈ p.domain, massControl r j p t z)
    (hx : x ∈ SectorSpace.domain r p k) (col : SectorSpace.coloured r j σ)
    (hl : legal l) (lo : 1 ≤ l.length) (hi : l.length ≤ 7) (f : Formula r j p t x σ l)
    (en : 0 ≤ E)
    (point : ∀ z ∈ p.domain, ∀ i : Index, ∀ q : Sample (r.a.topBit j+1),
      sign * mixed l (term r j p t x σ i (z,q)) x Finset.univ ≤
        P * cover r j p t z x σ l i (cloud q) * (price r j p z (positions x l) + E)) :
    sign * mixed l (sector p (rateField r j t) σ) x Finset.univ ≤
      coefficient r j p P * E + expense r j l.length * flowTree p (positions x l) := by
  have len : (positions x l).length = l.length := List.length_map _
  rw [f.2.2, ← len]
  refine outer h (by rwa [len]) (by rwa [len]) f.2.1 ?_
  intro z hz
  exact centre h (mass z hz) hx col hl hi f (add_nonneg (price_nn _ _ _ _ _ h.bn) en)
    (point z hz)

end Orient.Evo.Flow.Source
