import Order.WallEvent
import Order.WallGain
import Orient.Rec.Tests

/-! A wall failure only requires one flag per annulus. We may delete
every candidate wall in that annulus: their total number is cubic in
the radius, while a single failed test costs an eighth power. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Vib.Pinned

variable {r : Run} {j : ℕ} {p : Period} {b : Record} {X : Cloud}
  {N : ℕ → Finset Plane}

def allRings (r : Run) (j : ℕ) (p : Period) (X : Cloud) (N : ℕ → Finset Plane) :=
  (range j).biUnion fun i => (clean r j p X N i).image fun c => (i,c)

lemma in_rings {u : ℕ × Plane} :
    u ∈ allRings r j p X N ↔ u.1 < j ∧ u.2 ∈ clean r j p X N u.1 := by
  cases u
  simp [allRings]

lemma ring_disjoint (net : Hierarchy p (step r j) (active r j p X) N)
    (F : Finset (ℕ × Plane)) (sub : F ⊆ allRings r j p X N) :
    (F : Set (ℕ × Plane)).PairwiseDisjoint (fun u => ringIndices r j p b u.1 u.2) := by
  intro u hu v hv ne
  refine Finset.disjoint_left.mpr fun d hd hd' => ?_
  have h := net.disjoint (mem_filter.mp (in_rings.mp (sub hu)).2).1
    (mem_filter.mp (in_rings.mp (sub hv)).2).1 ne
  exact Set.disjoint_left.mp h (ring_mem hd) (ring_mem hd')

theorem ring_payment (net : Hierarchy p (step r j) (active r j p X) N)
    (cold : r.a.Cold)
    (price : ∀ i, let R := (r.a.R i:ℝ)
      8 ≤ R ∧ 8*r.a.c₂*r.a.β + r.a.C*(60*(400/r.a.η+5)^2*R^3) ≤ exp (-12)*(R/2)^8)
    (count : ∀ i c, ((ringIndices r j p b i c).card:ℝ) ≤
      60*(400/r.a.η+5)^2*(r.a.R i:ℝ)^3)
    (F : Finset (ℕ × Plane)) (sub : F ⊆ allRings r j p X N)
    (x : b.Space) (failed : ∀ u ∈ F, x ∈ wallHit r j p b u.1 u.2) :
    let I := F.biUnion fun u => ringIndices r j p b u.1 u.2
    (∀ d ∈ I, contrastAt r j p b d x < 1) →
    F.card * (8*r.a.c₂*r.a.β) + r.a.C*I.card ≤ ∑ d ∈ I, (testFee r j p b d x).toReal := by
  intro I finite
  have dis := ring_disjoint (b := b) net F sub
  unfold I
  rw [sum_biUnion dis,card_biUnion dis,Nat.cast_sum,mul_sum,← nsmul_eq_mul,← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨d,hd,test⟩ := failed u hu
  have nd := finite d (mem_biUnion.mpr ⟨u,hu,hd⟩)
  have cap := wall_failure (price u.1).1 test.le nd
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (count _ _) cold.2.1.le)).trans
    ((price u.1).2.trans (cap.trans ?_))
  exact single_le_sum (f := fun d => (testFee r j p b d x).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) hd

end Orient.Rec
