import Order.FlowIntegralDefs

/-! Apply the mixed integral theorem on the product space and also on
each individual slice. Product integrability alone would only give the
slice assertion for almost every centre. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow.Exchange
open Concrete Swap.Jet Thin

variable {k : ℕ} {s : Set (Args k)} {x y : Args k} {K : ℝ}

private lemma integrate {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (hs : IsOpen s) (nn : 0 ≤ K) (F : α → SectorFn k)
    (data : ∀ y ∈ s, ∀ B, Measurable (fun a => F a y B) ∧
      ∀ a, SectorPartials.Data K y 7 (fun v => F a v B)) :
    SmoothOn 7 s (fun y B => ∫ a, F a y B ∂μ) ∧
    ∀ l : List (Op k), l.length ≤ 7 → ∀ y ∈ s, ∀ B,
      Integrable (fun a => mixed l (F a) y B) μ ∧
      mixed l (fun v A => ∫ a, F a v A ∂μ) y B = ∫ a, mixed l (F a) y B ∂μ := by
  have bound (a : α) (B : Finset (Fin k)) := SectorPartials.to_bound hs nn
    (f := fun v => F a v B) (n := 7) (fun y hy => (data y hy B).2 a)
  obtain ⟨smooth, _, words⟩ := mixed_integral hs μ F ((1+(k:ℝ)*2)^7*K) (by positivity)
    (fun y hy B => (data y hy B).1) (fun a B => (bound a B).1)
    (fun a y hy B => (bound a B).2 y hy)
  exact ⟨smooth, fun l hl y hy B => (words l hl y hy B).2⟩

private lemma mixed_sum {ι : Type} (hs : IsOpen s) (I : Finset ι) (F : ι → SectorFn k)
    (h : ∀ i, SmoothOn 7 s (F i)) (l : List (Op k)) (hl : l.length ≤ 7)
    (hy : y ∈ s) (B) :
    mixed l (fun v A => ∑ i ∈ I, F i v A) y B = ∑ i ∈ I, mixed l (F i) y B := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_mul] using MixedExp.scale 0 (fun _ _ => 0) l y B
  | @insert i I hi ih =>
    have sm : SmoothOn 7 s (fun v A => ∑ b ∈ I, F b v A) :=
      fun A => ContDiffOn.sum fun b _ => h b A
    simp only [Finset.sum_insert hi]
    rw [MixedExp.add hs (h i) sm l hl hy B, ih]

variable {r : Run} {j : ℕ} {p : Period} {t : ℝ} {σ : Fin k → Bits}

-- The index set is frozen at the full base tuple for every face.
def total (r : Run) (j : ℕ) (p : Period) (t : ℝ) (x : Args k) (σ : Fin k → Bits) :
    SectorFn k := fun y B =>
  ∑ i ∈ indices r j (sites p σ x Finset.univ),
    ∫ a, term r j p t x σ i a y B ∂ActionMeasure.changes r j p

def slice (r : Run) (j : ℕ) (p : Period) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (l : List (Op k)) (y : Args k) (B : Finset (Fin k)) (i : Index) (z : Plane) :=
  ∫ q, mixed l (term r j p t x σ i (z,q)) y B ∂reference (r.a.topBit j+1) p.domain

theorem exchange (η : 0 < r.a.η) (hx : x ∈ SectorSpace.domain r p k)
    (col : SectorSpace.coloured r j σ) (nn : 0 ≤ K)
    (terms : Action.Average.Terms r j p (integrand r j p t) K)
    (l : List (Op k)) (hl : l.length ≤ 7) (hy : y ∈ SectorSpace.domain r p k)
    (B : Finset (Fin k)) :
    (∀ z : Plane, ∀ i : Index, Integrable
      (fun q => mixed l (term r j p t x σ i (z,q)) y B)
      (reference (r.a.topBit j+1) p.domain)) ∧
    IntegrableOn (fun z => ∑ i ∈ indices r j (sites p σ x Finset.univ),
      slice r j p t x σ l y B i z) p.domain ∧
    mixed l (total r j p t x σ) y B =
      ∫ z in p.domain, ∑ i ∈ indices r j (sites p σ x Finset.univ),
        slice r j p t x σ l y B i z := by
  let μ := volume.restrict p.domain
  let ν := reference (r.a.topBit j+1) p.domain
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr p.domain_lt_top.ne
  have : IsFiniteMeasure ν := reference_finite _ p.domain_lt_top.ne
  have hs := SectorSpace.domain_open r p k
  have data (i : Index) (v) (hv : v ∈ SectorSpace.domain r p k) :=
    term_data η hx col nn terms i hv
  let T := term r j p t x σ
  let I := indices r j (sites p σ x Finset.univ)
  constructor
  · intro z i
    have one := integrate ν hs nn (fun q => T i (z,q))
      (fun v hv A => ⟨(data i v hv A).1.comp (measurable_prodMk_left (x := z)),
        fun q => (data i v hv A).2 (z,q)⟩)
    exact (one.2 l hl y hy B).1
  have product (i : Index) := integrate (μ.prod ν) hs nn (T i) (data i)
  have word (i : Index) := (product i).2 l hl y hy B
  have int (i : Index) (_ : i ∈ I) : Integrable (slice r j p t x σ l y B i) μ :=
    (word i).1.integral_prod_left
  refine ⟨integrable_finsetSum I int, ?_⟩
  let G (i : Index) : SectorFn k := fun v A => ∫ a, T i a v A ∂(μ.prod ν)
  change mixed l (fun v A => ∑ i ∈ I, G i v A) y B =
    ∫ z, ∑ i ∈ I, slice r j p t x σ l y B i z ∂μ
  rw [mixed_sum hs I G (fun i => (product i).1) l hl hy B, integral_finsetSum I int]
  exact Finset.sum_congr rfl fun i _ => (word i).2.trans (integral_prod _ (word i).1)

end Orient.Evo.Flow.Exchange
