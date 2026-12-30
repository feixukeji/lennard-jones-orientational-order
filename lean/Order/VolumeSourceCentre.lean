import Order.VolumeSourceOutside

/-! First operations of the rate on one period. The two exterior regions
can use different coordinate frames and opposite signs. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Source
open Concrete Thin Swap.Jet

structure Data (r : Run) (j : ℕ) (p : Period) (t Q : ℝ) : Prop where
  sc : Flow.Source.Scale r j p Q
  cb : r.a.C ≤ r.B₀ j
  terms : Flow.termBound r j p t Q
  mass : ∀ z ∈ p.domain, Flow.massControl r j p t z
  formula : ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k),
    x ∈ SectorSpace.domain r p k → SectorSpace.coloured r j σ →
      Flow.Source.Formula r j p t x σ [o]

variable {r : Run} {j k : ℕ} {p : Period} {t B Q sign : ℝ} {D : Disc}
  {x : Args k} {σ : Fin k → Bits}

private lemma one_legal (o : Op k) : Flow.legal [o] := by
  intro i l ne
  exact (ne (Subsingleton.elim (α := Fin 1) i l)).elim

lemma Data.centre (h : Data r j p t Q) (hx : x ∈ SectorSpace.domain r p k)
    (col : SectorSpace.coloured r j σ) (o : Op k) (hs : |sign| = 1)
    {z : Plane} (hz : z ∈ p.domain) :
    sign * Flow.atCentre r j p t x σ [o] z ≤
      Flow.Source.massFactor r j Q * Flow.price r j p z [x o.1] := by
  let μ := reference (r.a.topBit j+1) p.domain
  let I := Flow.indices r j (Flow.sites p σ x Finset.univ)
  let G (i : Flow.Index) (q : Sample (r.a.topBit j+1)) :=
    mixed [o] (Flow.term r j p t x σ i (z,q)) x Finset.univ
  let W (i : Flow.Index) (q : Sample (r.a.topBit j+1)) :=
    Flow.cover r j p t z x σ [o] i (cloud q)
  let T := Flow.price r j p z [x o.1]
  have hl := one_legal o
  have len : [o].length ≤ 7 := by simp
  obtain ⟨int, bound⟩ := Flow.cover_bound (h.mass z hz) h.sc.dn hx col hl len
  have data := h.formula k x σ o hx col
  have each (i) : sign * (∫ q, G i q ∂μ) ≤ Q * (∫ q, W i q ∂μ) * T := by
    have le (q) : sign * G i q ≤ Q * W i q * T :=
      (Flow.sign_le hs).trans ((h.terms z hz k x σ hx col [o] hl le_rfl len i q).1 (by simp))
    have b := integral_mono ((data.1 z i).const_mul sign) (((int i).const_mul Q).mul_const T) le
    rw [integral_const_mul, integral_mul_const, integral_const_mul] at b
    exact b
  change sign * (∑ i ∈ I, ∫ q, G i q ∂μ) ≤ _
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, Flow.Source.massFactor, mul_assoc Q Flow.chargeCount]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (zero_le_one.trans h.sc.pn)) (Flow.price_nn _ _ _ _ _ h.sc.bn)

lemma Data.exterior (h : Data r j p t Q) (hp : 8*D.R ≤ p.L) (e : Plane ≃ᵢ Plane)
    (hx : x ∈ SectorSpace.domain r p k) (col : SectorSpace.coloured r j σ)
    (o : Op k) {y : Plane} (hy : y ∈ Metric.closedBall D.z D.R) (eq : x o.1 = e y)
    (bn : 0 ≤ B) (hs : |sign| = 1) :
    sign * (∫ z in outside r.a j D e p, Flow.atCentre r j p t x σ [o] z) ≤
      outsideCost r.a Q * allowance r j D y B := by
  have sub : outside r.a j D e p ⊆ p.domain := sdiff_subset
  have int := (h.formula k x σ o hx col).2.1.mono_set sub
  have it := (h.sc.price_bound (L := [e y]) le_rfl (by simp)).1.mono_set sub
  have point (z) (hz : z ∈ outside r.a j D e p) := h.centre hx col o hs (sub hz)
  simp only [eq] at point
  have le := setIntegral_mono_on (int.const_mul sign) (it.const_mul (Flow.Source.massFactor r j Q))
    (outside_meas ..) point
  rw [integral_const_mul, integral_const_mul] at le
  exact le.trans (exterior_price h.sc h.cb hp e bn hy)

private lemma base (num : Numeric r.a) (v : r.a.Valid) (c : r.a.Cold)
    (b : Budgets r j) : r.a.C ≤ r.B₀ j := by
  have nn : 0 ≤ ∑ i ∈ Finset.Icc 1 7, r.size j i := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [b.size]
    exact (budget_le v.2.2.2.2.2.2.2.2.2.2.1 j).1
  unfold Run.B₀
  linarith [le_mul_of_one_le_right c.2.1.le (by linarith [num.big,num.cold] : 1 ≤ r.a.β)]

theorem periods (w : Window) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → ∀ p : Period, a.radius j ≤ p.L →
      ∀ t ∈ Icc (0:ℝ) 1, Data (run a U) j p t Q := by
  obtain ⟨P, pn, product⟩ := Flow.weighted_exponential
  have qn : 1 ≤ 2^7*P := one_le_mul_of_one_le_of_one_le (by norm_num) pn
  refine ⟨_, qn, ?_⟩
  filter_upwards [Flow.Source.scales w _ qn, Flow.flow_terms w pn product, flow_norms w,
    Flow.flow_integral w, Flow.flow_mass w, Flow.flow_density w, sector_evolution w, lemma81 w]
    with a scale terms norms formula mass density evo incoming
  intro num v c U hu j hi p hp t ht
  have work := (norms num v c U hu j hi p hp t ht).1
  have coef := (density num v c U hu j hi p hp t ht).1
  have sol := (evo num v c U hu j hi).1
  refine ⟨scale num v c U j p hp, base num v c ⟨fun _ => rfl,rfl⟩,
    terms num v c U hu j hi p hp t ht work, ?_, ?_⟩
  · exact mass num v c U hu j hi (incoming num v c U hu j hi) sol p hp coef t ht work.1
  exact fun k x σ o hx col => formula num v c U hu j hi p hp t ht work k x σ hx col [o] (by simp)

end Orient.Evo.Volume.Source
