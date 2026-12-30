import LJ.Statement
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Configurations modulo a group, and mass transport

The paper treats free, frozen and periodic configurations together.  Here `κ` labels the points of
`Y`, a group `G` acts on the labels by translations of the plane, and `rep` contains exactly one
label from each orbit.  For free and frozen configurations `G` is trivial and `rep = univ`; for
periodic ones `G` is the lattice of periods.  Counting is done over `rep`, in `ℝ≥0∞`.
-/

open scoped ENNReal

namespace LJ.Local

open LJ

structure Conf (G κ : Type) [Group G] [MulAction G κ] where
  y : κ → Plane
  inj : Function.Injective y
  tr : G → Plane
  equi : ∀ g k, y (g • k) = y k + tr g
  rep : Set κ
  uniq : ∀ k, ∃! g : G, g • k ∈ rep

namespace Conf

variable {G κ : Type} [Group G] [MulAction G κ] (C : Conf G κ)

lemma sub_smul (g : G) (i j : κ) : C.y (g • i) - C.y (g • j) = C.y i - C.y j := by
  rw [C.equi, C.equi, add_sub_add_right_eq_sub]

/-- `κ` is the disjoint union of the translates of `rep`. -/
noncomputable def orbitEquiv : G × C.rep ≃ κ :=
  Equiv.ofBijective (fun x => x.1 • x.2.1) (by
    constructor
    · rintro ⟨g, j⟩ ⟨g', j'⟩ h
      dsimp only at h
      have h1 : g⁻¹ • (g • j.1) ∈ C.rep := by rw [inv_smul_smul]; exact j.2
      have h2 : g'⁻¹ • (g • j.1) ∈ C.rep := by rw [h, inv_smul_smul]; exact j'.2
      have e : g = g' := inv_injective ((C.uniq (g • j.1)).unique h1 h2)
      subst e
      exact Prod.ext rfl (Subtype.ext (MulAction.injective g h))
    · intro k
      obtain ⟨g, hg, _⟩ := C.uniq k
      exact ⟨(g⁻¹, ⟨g • k, hg⟩), by simp⟩)

lemma orbitEquiv_apply (g : G) (j : C.rep) : C.orbitEquiv (g, j) = g • j.1 := rfl

lemma tsum_orbit (f : κ → ℝ≥0∞) : ∑' k, f k = ∑' j : C.rep, ∑' g : G, f (g • j.1) := by
  rw [← C.orbitEquiv.tsum_eq f, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

/-- Mass transport: what is sent out equals what is received, per fundamental domain. -/
theorem mass_transport (f : κ → κ → ℝ≥0∞) (hf : ∀ (g : G) i j, f (g • i) (g • j) = f i j) :
    ∑' i : C.rep, ∑' k, f i.1 k = ∑' j : C.rep, ∑' k, f k j.1 := by
  have h1 : ∀ i : C.rep, ∑' k, f i.1 k = ∑' j : C.rep, ∑' g : G, f i.1 (g • j.1) :=
    fun i => C.tsum_orbit _
  have h2 : ∀ j : C.rep, ∑' k, f k j.1 = ∑' i : C.rep, ∑' g : G, f (g • i.1) j.1 :=
    fun j => C.tsum_orbit fun k => f k j.1
  rw [tsum_congr h1, tsum_congr h2, ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  rw [← (Equiv.inv G).tsum_eq fun g => f (g • i.1) j.1]
  refine tsum_congr fun g => ?_
  have := hf g⁻¹ i.1 (g • j.1)
  rw [inv_smul_smul] at this
  exact this.symm

open Classical in
/-- Number of points of `P`, counted in `rep`. -/
noncomputable def cnt (P : Set κ) : ℝ≥0∞ := ∑' i : C.rep, if i.1 ∈ P then 1 else 0

lemma cnt_mono {P Q : Set κ} (h : P ⊆ Q) : C.cnt P ≤ C.cnt Q := by
  classical
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : i.1 ∈ P
  · rw [if_pos hi, if_pos (h hi)]
  · rw [if_neg hi]; exact zero_le

lemma cnt_union_le (P Q : Set κ) : C.cnt (P ∪ Q) ≤ C.cnt P + C.cnt Q := by
  classical
  unfold cnt
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hp : i.1 ∈ P
  · rw [if_pos (show i.1 ∈ P ∪ Q from Or.inl hp), if_pos hp]; exact le_self_add
  · by_cases hq : i.1 ∈ Q
    · rw [if_pos (show i.1 ∈ P ∪ Q from Or.inr hq), if_pos hq]; exact le_add_self
    · rw [if_neg (show i.1 ∉ P ∪ Q by rintro (h | h); exacts [hp h, hq h])]; exact zero_le

/-- A bound for all finite subsets bounds the count of a set of labels. -/
lemma tsum_ite_le_of_card {P : κ → Prop} [DecidablePred P] {M : ℝ≥0∞}
    (h : ∀ T : Finset κ, (∀ i ∈ T, P i) → (T.card : ℝ≥0∞) ≤ M) :
    ∑' i, (if P i then (1 : ℝ≥0∞) else 0) ≤ M := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact h _ fun i hi => (Finset.mem_filter.mp hi).2

lemma cnt_le_of_card {P : Set κ} {M : ℝ≥0∞}
    (h : ∀ T : Finset C.rep, (∀ i ∈ T, i.1 ∈ P) → (T.card : ℝ≥0∞) ≤ M) : C.cnt P ≤ M := by
  classical
  unfold cnt
  exact tsum_ite_le_of_card h

/-- If every point of `P` is related to a point of `Q`, and every point of `Q` to at most `M`
points of `P`, then `#P ≤ M #Q`. -/
theorem cnt_le_mul {P Q : Set κ} {r : κ → κ → Prop} {M : ℝ≥0∞}
    (hP : ∀ (g : G) i, g • i ∈ P ↔ i ∈ P) (hQ : ∀ (g : G) i, g • i ∈ Q ↔ i ∈ Q)
    (hr : ∀ (g : G) i j, r (g • i) (g • j) ↔ r i j) (h1 : ∀ i ∈ P, ∃ j ∈ Q, r i j)
    (h2 : ∀ j ∈ Q, ∀ T : Finset κ, (∀ i ∈ T, i ∈ P ∧ r i j) → (T.card : ℝ≥0∞) ≤ M) :
    C.cnt P ≤ M * C.cnt Q := by
  classical
  set f : κ → κ → ℝ≥0∞ := fun i j => if i ∈ P ∧ j ∈ Q ∧ r i j then 1 else 0 with hf
  have hinv : ∀ (g : G) i j, f (g • i) (g • j) = f i j := by
    intro g i j; simp only [hf, hP, hQ, hr]
  have a1 : C.cnt P ≤ ∑' i : C.rep, ∑' k, f i.1 k := by
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : i.1 ∈ P
    · obtain ⟨j, hj, hij⟩ := h1 _ hi
      rw [if_pos hi]
      refine le_trans ?_ (ENNReal.le_tsum j)
      simp only [hf]; rw [if_pos ⟨hi, hj, hij⟩]
    · rw [if_neg hi]; exact zero_le
  refine a1.trans ?_
  rw [C.mass_transport f hinv]
  unfold cnt
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j.1 ∈ Q
  · rw [if_pos hj, mul_one]
    refine (tsum_ite_le_of_card fun T hT => ?_)
    exact h2 j.1 hj T fun i hi => ⟨(hT i hi).1, (hT i hi).2.2⟩
  · rw [if_neg hj, mul_zero]
    refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun i => ?_)
    simp only [hf]; rw [if_neg fun h => hj h.2.1]

/-- Chebyshev's inequality for counts. -/
lemma cnt_mul_le_tsum {P : Set κ} {f : κ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ i ∈ P, c ≤ f i) :
    c * C.cnt P ≤ ∑' i : C.rep, f i.1 := by
  classical
  unfold cnt
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : i.1 ∈ P
  · rw [if_pos hi, mul_one]; exact h _ hi
  · rw [if_neg hi, mul_zero]; exact zero_le

end Conf

end LJ.Local
