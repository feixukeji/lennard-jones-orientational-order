import LJLocal.StatementExact

/-!
# Frozen boundary conditions and compressed crystals: statements

`S` is a finite set of sites of the triangular lattice of spacing `ℓ`; particles are frozen at all
other sites.  The spacing is `ℓ = a t^{-1/6}` with `t ∈ [1, 2]`; `t = 1` is the ground state.
-/

namespace LJ.Local

open LJ

/-- The spacing `ℓ = a t^{-1/6}`. -/
noncomputable def spc (t : ℝ) : ℝ := aLJ * t ^ (-(1 / 6) : ℝ)

/-- `μ_t = |e| (7 t² - 8 t)`. -/
noncomputable def muT (t : ℝ) : ℝ := |eTri| * (7 * t ^ 2 - 8 * t)

/-- All points: the movable ones, and the frozen ones at the sites outside `S`. -/
noncomputable def withFrozen (ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} (x : ι → Plane) :
    ι ⊕ {p : ℤ × ℤ // p ∉ S} → Plane :=
  Sum.elim x fun p => triPoint ℓ p.1

/-- `H(X)`: the energy of the movable points, including the interaction with the frozen ones.
(In Lean `V 0 = 0`, so the diagonal of the double sum does not contribute.) -/
noncomputable def frozenEnergy (ℓ : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι]
    (x : ι → Plane) : ℝ :=
  (∑ i, ∑ j, V ‖x i - x j‖) / 2 +
    ∑ i, ∑' p : {p : ℤ × ℤ // p ∉ S}, V ‖x i - triPoint ℓ p.1‖

/-- `δ_t(X; S) = H(X) - H(S) - μ_t (#X - #S)`. -/
noncomputable def frozenExcess (t : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} [Fintype ι]
    (x : ι → Plane) : ℝ :=
  frozenEnergy (spc t) S x - frozenEnergy (spc t) S (fun s : S => triPoint (spc t) s.1) -
    muT t * ((Fintype.card ι : ℝ) - S.card)

/-- The configuration multiplied by `a / ℓ`. -/
noncomputable def rescaled (t : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type*} (x : ι → Plane) :
    ι ⊕ {p : ℤ × ℤ // p ∉ S} → Plane :=
  fun k => (aLJ / spc t) • withFrozen (spc t) S x k

/-- Theorem 1.4 for frozen boundary conditions, at every spacing `ℓ = a t^{-1/6}`: the number of
points, movable or frozen, that are `(R, ε)`-defective at spacing `ℓ` is at most `C(R, ε) δ_t`. -/
def LocalOrderFrozenExplicit : Prop :=
  ∀ t : ℝ, 1 ≤ t → t ≤ 2 → ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
    ∀ (S : Finset (ℤ × ℤ)) (N : ℕ) (x : Fin N → Plane),
      Function.Injective (withFrozen (spc t) S x) →
      {k | ¬ Good R ε (rescaled t S x) k}.Finite ∧
        ({k | ¬ Good R ε (rescaled t S x) k}.ncard : ℝ) ≤ Creg R ε * frozenExcess t S x

end LJ.Local
