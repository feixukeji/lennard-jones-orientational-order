import LJLow.StatementPressure
import LJLow.StatementTrees

/-!
# Part III: definitions

The potential has the exponents `12` and `n`, `3 < n < 12`.  The plane is divided into the unit squares `q + [0,1)²`, `q ∈ ℤ²`, and
each unit square into `M²` cells of side `1/M`.  Sets of unit squares are identified with subsets of `ℤ²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.LowStatement

open LJ

open Classical in
/-- `∫ F dΠ_D = ∑_k 1/k! ∫_{D^k} F({x₁, …, x_k}) dx`, the integral over the finite subsets of `D`. -/
noncomputable def configInt (D : Set Plane) (F : Finset Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * ∫⁻ x in {x : Fin k → Plane | ∀ i, x i ∈ D}, F (Finset.univ.image x)

open Classical in
/-- The energy `E(X)`, the sum of `V(|x - y|)` over the pairs of points of `X`. -/
noncomputable def pairSum (n : ℝ) (X : Finset Plane) : ℝ := 1 / 2 * ∑ x ∈ X, ∑ y ∈ X.erase x, Gen.V 12 n (dist x y)

/-- `ω(X) = exp(βμ #X - β E(X))`. -/
noncomputable def weight (n β μ : ℝ) (X : Finset Plane) : ℝ := Real.exp (β * μ * X.card - β * pairSum n X)

/-- The unit square `q + [0,1)²`. -/
def unitSq (q : ℤ × ℤ) : Set Plane := {z | ((q.1 : ℝ) ≤ z 0 ∧ z 0 < q.1 + 1) ∧ (q.2 : ℝ) ≤ z 1 ∧ z 1 < q.2 + 1}

/-- The part of the plane which corresponds to a set of squares. -/
def region (G : Set (ℤ × ℤ)) : Set Plane := ⋃ q ∈ G, unitSq q

/-- `𝒩(X)`: the squares `q` such that some square `q'` with `|q - q'|_∞ ≤ K` contains a point of `X`. -/
def occNbhd (K : ℕ) (X : Set Plane) : Set (ℤ × ℤ) := {q | ∃ q' : ℤ × ℤ, |q.1 - q'.1| ≤ K ∧ |q.2 - q'.2| ≤ K ∧ ∃ x ∈ X, x ∈ unitSq q'}

/-- `∂G`: the sites of `G` which are adjacent to the complement. -/
def innerBd (G : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {x | x ∈ G ∧ ∃ y, y ∉ G ∧ Z2.Adj x y}

open Classical in
/-- `w₀(G) = ∫ 1{∂G ⊆ 𝒩(X) ⊆ G} ω dΠ`. -/
noncomputable def wZero (n β μ : ℝ) (K : ℕ) (G : Finset (ℤ × ℤ)) : ℝ≥0∞ :=
  configInt (region G) fun X => if innerBd G ⊆ occNbhd K X ∧ occNbhd K (X : Set Plane) ⊆ G then ENNReal.ofReal (weight n β μ X) else 0

/-- The cell with the index `c`: `c/M + [0,1/M)²`. -/
def cell (M : ℕ) (c : ℤ × ℤ) : Set Plane :=
  {z | ((c.1 : ℝ) / M ≤ z 0 ∧ z 0 < (c.1 + 1) / M) ∧ (c.2 : ℝ) / M ≤ z 1 ∧ z 1 < (c.2 + 1) / M}

/-- The index of the cell which contains `z`. -/
noncomputable def cellIx (M : ℕ) (z : Plane) : ℤ × ℤ := (⌊M * z 0⌋, ⌊M * z 1⌋)

/-- The unit square which contains the cell. -/
def cellSq (M : ℕ) (c : ℤ × ℤ) : ℤ × ℤ := (c.1 / M, c.2 / M)

/-- The distance of the centres of two cells, one of them with the index `0`. -/
noncomputable def cellNorm (M : ℕ) (w : ℤ × ℤ) : ℝ := √((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) / M

/-- `v_{cc'} = sup {V⁻(x - y) : x ∈ c, y ∈ c'}`. -/
noncomputable def attr (n : ℝ) (M : ℕ) (c c' : ℤ × ℤ) : ℝ :=
  sSup {t | ∃ x ∈ cell M c, ∃ y ∈ cell M c', t = max (-Gen.V 12 n (dist x y)) 0}

/-- `A₀ = 1 + ∑_{w ≠ 0} (1 + |w|) v_w`. -/
noncomputable def attrSum (n : ℝ) (M : ℕ) : ℝ := 1 + ∑' w : ℤ × ℤ, if w = 0 then 0 else (1 + cellNorm M w) * attr n M 0 w

/-- The choice of the size of the cells: `M ≥ 4` and `V(√2/M) ≥ 40 A₀`. -/
def GoodCells (n : ℝ) (M : ℕ) : Prop := 4 ≤ M ∧ 40 * attrSum n M ≤ Gen.V 12 n (√2 / M)

open Classical in
/-- `u_G(X) = ∑_{c occupied} ∑_{c' ⊄ G} v_{cc'}`. -/
noncomputable def outerAttr (n : ℝ) (M : ℕ) (G : Set (ℤ × ℤ)) (X : Finset Plane) : ℝ :=
  ∑ c ∈ X.image (cellIx M), ∑' c' : ℤ × ℤ, if cellSq M c' ∈ G then 0 else attr n M c c'

open Classical in
/-- `w*(G) = ∫ 1{∂G ⊆ 𝒩(X) ⊆ G} ω e^{β u_G} dΠ`. -/
noncomputable def wStar (n β μ : ℝ) (K M : ℕ) (G : Finset (ℤ × ℤ)) : ℝ≥0∞ :=
  configInt (region G) fun X => if innerBd G ⊆ occNbhd K X ∧ occNbhd K (X : Set Plane) ⊆ G then
    ENNReal.ofReal (weight n β μ X * Real.exp (β * outerAttr n M G X)) else 0

/-- Hypothesis `(U)_{K,γ}` at `(β, μ)`: `log w*(G) ≤ β p |G| - γ β b(G)` for all finite connected `G ⊆ ℤ²`. -/
def HypU (n β μ : ℝ) (K M : ℕ) (γ : ℝ) : Prop := ∀ G : Finset (ℤ × ℤ), (Z2.induce (G : Set (ℤ × ℤ))).Connected →
  wStar n β μ K M G ≤ ENNReal.ofReal (Real.exp (β * pressure 12 n β μ * G.card - γ * β * missing G))

end LJ.LowStatement