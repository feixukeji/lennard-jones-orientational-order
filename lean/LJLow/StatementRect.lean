import LJLow.StatementShapes

/-!
# Section 20: estimates which do not depend on `κ_*`, statements
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.LowStatement

open LJ

/-- The other coordinate. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The rectangle `[0, L₁] × [0, L₂]`. -/
def rectBox (L : Fin 2 → ℝ) : Set Plane := {z | ∀ i, z i ∈ Icc (0 : ℝ) (L i)}

/-- The number of the boundary cells at a side which is normal to the direction `i`: this side has the length `L (other i)`. -/
noncomputable def numCells (L : Fin 2 → ℝ) (i : Fin 2) : ℕ := ⌊L (other i) / 3⌋₊

/-- The boundary cells: `c = (i, far, k)`, where the side is normal to the direction `i`, `far = true` for the side `z i = L i` and
`far = false` for the side `z i = 0`, and `k` is the number of the interval along the side.  The depth of the cells is `3`. -/
def boundaryCell (L : Fin 2 → ℝ) (c : Fin 2 × Bool × ℕ) : Set Plane :=
  {z | z ∈ rectBox L ∧ (if c.2.1 then L c.1 - 3 ≤ z c.1 else z c.1 ≤ 3) ∧
    c.2.2 * (L (other c.1) / numCells L c.1) ≤ z (other c.1) ∧ z (other c.1) < (c.2.2 + 1) * (L (other c.1) / numCells L c.1)}

/-- The indices of the boundary cells. -/
def cellIndex (L : Fin 2 → ℝ) : Set (Fin 2 × Bool × ℕ) := {c | c.2.2 < numCells L c.1}

/-- `γ_w = ½ |V(√85)|`. -/
noncomputable def gammaW (n : ℝ) : ℝ := |Gen.V 12 n (√85)| / 2

open Classical in
/-- The integral of `ω` over the `X ⊆ R` such that the boundary cells which contain a point of `X` are exactly those in `Θ`. -/
noncomputable def cellIntegral (n β μ : ℝ) (L : Fin 2 → ℝ) (Θ : Finset (Fin 2 × Bool × ℕ)) : ℝ≥0∞ :=
  configInt (rectBox L) fun X =>
    if ∀ c ∈ cellIndex L, (∃ x ∈ X, x ∈ boundaryCell L c) ↔ c ∈ Θ then ENNReal.ofReal (weight n β μ X) else 0

/-- **Theorem 20.1** (van der Waals gluing).  For all `3 < n < 12`, `β > 0`, `μ`, `L₁, L₂ ≥ 3` and all sets `Θ` of boundary cells
`∫_{S_Θ} ω dΠ_R ≤ exp(β p (L₁ + 1)(L₂ + 1) - γ_w β #Θ)`. -/
def VdwGluing : Prop := ∀ n β μ : ℝ, 3 < n → n < 12 → 0 < β → ∀ L : Fin 2 → ℝ, (∀ i, 3 ≤ L i) →
  ∀ Θ : Finset (Fin 2 × Bool × ℕ), (Θ : Set (Fin 2 × Bool × ℕ)) ⊆ cellIndex L →
    cellIntegral n β μ L Θ ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * ((L 0 + 1) * (L 1 + 1)) - gammaW n * β * Θ.card))

/-- For `n = 6`, `γ_w = 1.62… · 10⁻⁶`. -/
def GammaWSix : Prop := 1.62e-6 ≤ gammaW 6 ∧ gammaW 6 < 1.63e-6

open Classical in
/-- The integral of `ω` over the `X ⊆ R` for which every boundary cell is occupied. -/
noncomputable def solidRect (n β μ : ℝ) (L : Fin 2 → ℝ) : ℝ≥0∞ :=
  configInt (rectBox L) fun X =>
    if ∀ c ∈ cellIndex L, ∃ x ∈ X, x ∈ boundaryCell L c then ENNReal.ofReal (weight n β μ X) else 0

/-- **Corollary 20.2.**  The bound for rectangles, and the range in which `β p ≤ 2`. -/
def SolidRectangles : Prop := (∀ n β μ : ℝ, 3 < n → n < 12 → 0 < β → ∀ L : Fin 2 → ℝ, (∀ i, 3 ≤ L i) → β * pressure 12 n β μ ≤ 2 →
    (28 ≤ β * gammaW n →
      solidRect n β μ L ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * (L 0 * L 1) - 1 / 4 * gammaW n * β * (L 0 + L 1)))) ∧
    (n = 6 → 10 ^ 8 ≤ β →
      solidRect n β μ L ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * (L 0 * L 1) - 5e-7 * β * (L 0 + L 1))))) ∧
  ∀ n : ℝ, 3 < n → n < 12 → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β μ : ℝ, β₀ ≤ β → μ ≤ muStar 12 n β + 1 / β → β * pressure 12 n β μ ≤ 2

/-- **Proposition 20.4** (thin shapes). -/
def ThinShapes : Prop := ∀ n : ℝ, 3 < n → n < 12 → ∃ c₁ : ℝ, 0 < c₁ ∧
  (∀ K : ℕ, 10 ≤ K → ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β μ : ℝ, β₁ ≤ β → |μ - muStar 12 n β| ≤ 1 / β →
    ∀ G : Finset (ℤ × ℤ), (G.card : ℝ) ≤ c₁ / (12 * K) * β * missing G →
      wZero n β μ K G ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * G.card - c₁ / (8 * K) * β * missing G))) ∧
  (4 < n → ∀ M : ℕ, GoodCells n M → ∃ K₁ : ℕ, ∀ K : ℕ, 10 ≤ K → K₁ ≤ K → ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β μ : ℝ, β₁ ≤ β →
    |μ - muStar 12 n β| ≤ 1 / β → ∀ G : Finset (ℤ × ℤ), (G.card : ℝ) ≤ c₁ / (12 * K) * β * missing G →
      wStar n β μ K M G ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * G.card - c₁ / (16 * K) * β * missing G)))

/-- **Proposition 20.5** (rectangles and complementary pairs of squares). -/
def RectanglesAndPairs : Prop := ∀ n β μ : ℝ, 3 < n → n < 12 → 0 < β → ∀ K : ℕ, 2 ≤ K →
  (∀ a b : ℤ × ℤ, 2 * K + 1 ≤ b.1 - a.1 + 1 → 2 * K + 1 ≤ b.2 - a.2 + 1 →
    wZero n β μ K (Finset.Icc a b) ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * (Finset.Icc a b).card -
      1 / 4 * (2 * K + 2 : ℝ) ^ (-n - 1) * β * missing (Finset.Icc a b)))) ∧
  ∀ (M : ℕ) (G W : Finset (ℤ × ℤ)), Disjoint G W → G ∪ W = Finset.Icc ((1, 1) : ℤ × ℤ) (M, M) →
    wZero n β μ K G * wZero n β μ K W ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * (M : ℝ) ^ 2 -
      1 / (4 * (2 * K + 1 : ℝ) ^ 2) * (3 * K + 3 : ℝ) ^ (-n) * β *
        {p : (ℤ × ℤ) × (ℤ × ℤ) | p.1 ∈ G ∧ p.2 ∈ W ∧ Z2.Adj p.1 p.2}.ncard - (2 * K + 2 : ℝ) ^ (-n - 1) * β * M))

end LJ.LowStatement