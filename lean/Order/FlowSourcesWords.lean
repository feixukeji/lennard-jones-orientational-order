import Order.FlowSourcesIntegral

/-! Pass from the signed estimate to the source inequality for the
original tuple of operations, retaining the seventh-order gap. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow.Source
open Concrete Swap.Jet Thin

variable {r : Run} {j k n : ℕ} {p : Period} {t P : ℝ}
  {x : Args k} {σ : Fin k → Bits} {o : Fin n → Op k}

private lemma word_legal {η : ℝ} (ok : allowed η p x o) : legal (List.ofFn o) := by
  intro i u ne eq
  simp only [List.get_ofFn] at eq ⊢
  exact ok.2 (Fin.cast List.length_ofFn i) (Fin.cast List.length_ofFn u)
    (fun h => ne (Fin.ext (congrArg (fun b : Fin n => b.val) h))) eq

private lemma weight (p : Period) (x : Args k) (o : Fin n → Op k) :
    flowTree p (positions x (List.ofFn o)) = tree p x o := by
  rw [positions, List.map_ofFn, Restrict.tree_positions]
  rfl

private lemma signed_le_abs {sign : ℝ} (hs : |sign| = 1) (u : ℝ) : sign*u ≤ |u| := by
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, hs, one_mul]

theorem estimate (h : Scale r j p P) (mass : ∀ z ∈ p.domain, massControl r j p t z)
    (terms : termBound r j p t P) (lo : 1 ≤ n) (hi : n ≤ 7)
    (ok : allowed r.a.η p x o) (col : SectorSpace.coloured r j σ)
    (f : Formula r j p t x σ (List.ofFn o)) :
    let F := mixed (List.ofFn o) (sector p (r.flow j t) σ) x Finset.univ
    let G := mixed (List.ofFn o) (sector p (rateField r j t) σ) x Finset.univ
    (n ≤ 6 → |G| ≤ expense r j n * tree p x o) ∧
    (n = 7 → ∀ S : ℝ, 0 ≤ S → periodOp r p (r.flow j t) 7 S →
      ∀ sign : ℝ, |sign| = 1 →
        sign * G ≤ coefficient r j p P * (S * tree p x o - sign * F) +
          expense r j n * tree p x o) := by
  have hl := word_legal ok
  have low : 1 ≤ (List.ofFn o).length := by simpa using lo
  have high : (List.ofFn o).length ≤ 7 := by simpa using hi
  have term (z) (hz : z ∈ p.domain) := terms z hz k x σ ok.1 col _ hl low high
  have bound {sign E : ℝ} := signed (sign := sign) (E := E) h mass (x := x) ok.1 col hl low high f
  intro F G
  constructor
  · intro le
    have each (sign : ℝ) (hs : |sign| = 1) : sign * G ≤ expense r j n * tree p x o := by
      have e := bound (sign := sign) (E := 0) le_rfl (by
        intro z hz i q
        rw [add_zero]
        exact (signed_le_abs hs _).trans ((term z hz i q).1 (by simpa using le)))
      rw [mul_zero, zero_add, List.length_ofFn, weight] at e
      exact e
    have a := each (-1) (by norm_num)
    have b := each 1 (by norm_num)
    rw [neg_one_mul] at a
    rw [one_mul] at b
    exact abs_le.mpr ⟨neg_le.mp a, b⟩
  intro top S sn op sign hs
  have full : |F| ≤ S * tree p x o := by
    have u : periodOp r p (r.flow j t) n S := by rw [top]; exact op
    exact u k x σ o ok
  have nonneg : 0 ≤ gap r j p t x σ (List.ofFn o) S sign := by
    rw [gap, weight]
    exact sub_nonneg.mpr ((signed_le_abs hs F).trans full)
  have e := bound (sign := sign) nonneg (fun z hz i q =>
    (term z hz i q).2 (List.length_ofFn.trans top) S sn op sign hs)
  rw [gap, weight, List.length_ofFn] at e
  exact e

end Orient.Evo.Flow.Source
