import Orient.Rec.NearCells
import Orient.Rec.Levels

noncomputable section
open LJ Filter Set
open scoped Classical
namespace Orient.Rec
open Concrete.Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}

lemma occupancy (hx : r.admissible j p X) (hb : 101 ≤ r.a.B)
    (buf : ∀ i, 6*r.a.buffer+40 ≤ r.a.R i)
    (h : Hierarchy p (step r j) (active r j p X) N) (γ : ℝ) :
    let b := encode r γ j p X
    (b.occupied p (r.a.M j) : ℝ) ≤ (Nat.clog 2 (2*r.a.R 0)+1:ℝ)*b.fixed +
      (Nat.clog 2 r.a.B+1:ℝ)*(100*W r j p X + 49*iso p (step r j) N j) := by
  intro b
  have hm : 1 < r.a.M j := by unfold Params.M; have := buf j; omega
  let f := fun l : ℕ => (((fixed r j p X).image (Record.cellIndex p (2^l))).card:ℝ)
  let g := fun i => ((late r j p X i).card:ℝ) + 49*(N i).card
  unfold Record.occupied
  rw [Nat.cast_sum]
  refine (sum_levels hm hb f g b.fixed (by positivity) (by intro i; unfold g; positivity)
    (fun _ => Nat.cast_le.mpr Finset.card_image_le) ?_).trans ?_
  · intro i l e
    unfold f g
    exact_mod_cast cell_count hx buf h e
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold g
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have t := Nat.cast_le (α := ℝ) |>.mpr (h.count j)
  push_cast at t
  linarith [delay hx (by omega),active_le r j p X j,Nat.cast_nonneg (α := ℝ) (N j).card]

def clean (r : Run) (j : ℕ) (p : Period) (X : Cloud) (N : ℕ → Finset Plane) (i : ℕ) :=
  (centres p (step r j) N i).filter fun x =>
    ∀ y ∈ (selections r j p X).image Prod.fst, y ∉ band p (step r j i) x

lemma clean_count (h : Hierarchy p (step r j) (active r j p X) N) :
    (iso p (step r j) N j:ℝ) ≤ W r j p X + ∑ i ∈ Finset.range j, ((clean r j p X N i).card:ℝ) := by
  let S := (selections r j p X).image Prod.fst
  let bad := fun i => (centres p (step r j) N i).filter fun x => ∃ y ∈ S, y ∈ band p (step r j i) x
  have eq (i) : (centres p (step r j) N i).card =
      (bad i).card + (clean r j p X N i).card := by
    have e := Finset.card_filter_add_card_filter_not (s := centres p (step r j) N i)
      (fun x => ∃ y ∈ S, y ∈ band p (step r j i) x)
    simpa [bad,clean,S] using e.symm
  have le : (S.card:ℝ) ≤ W r j p X :=
    (Nat.cast_le.mpr Finset.card_image_le).trans
      (le_trans (le_add_of_nonneg_left (by positivity)) (Record.W_lower (encode r 1 j p X) _))
  unfold iso
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Nat.cast_add,Nat.cast_sum (f := fun i => (clean r j p X N i).card)]
  exact add_le_add_left ((Nat.cast_le.mpr (h.delayed j S)).trans le) _

def hierarchyFactor (a : Params) :=
  (Nat.clog 2 (2*a.R 0)+2:ℝ)*a.geometryBound + 100*(Nat.clog 2 a.B+1:ℝ)+1

theorem hierarchy_cost (hx : r.admissible j p X) (hb : 101 ≤ r.a.B)
    (buf : ∀ i, 6*r.a.buffer+40 ≤ r.a.R i)
    (h : Hierarchy p (step r j) (active r j p X) N) {γ : ℝ}
    (hg : 0 ≤ r.a.geometryBound)
    (hk : ((encode r γ j p X).fixed:ℝ) ≤ r.a.geometryBound*W r j p X) :
    let b := encode r γ j p X
    let I := (iso p (step r j) N j:ℝ)
    b.fixed + (b.occupied p (r.a.M j):ℝ) + W r j p X ≤
      hierarchyFactor r.a * (W r j p X + I) ∧ (j:ℝ)+1 ≤ 4*W r j p X + I := by
  intro b I
  obtain ⟨e,f⟩ := hierarchy_gain hx (by omega) h
  refine ⟨?_,e.trans f⟩
  have g := occupancy hx hb buf h γ
  let t := (Nat.clog 2 (2*r.a.R 0)+2:ℝ)
  have h1 := mul_le_mul_of_nonneg_left hk (show 0 ≤ t by unfold t; positivity)
  have h2 : 0 ≤ t*r.a.geometryBound*I := by unfold t I; positivity
  have h3 : 0 ≤ (Nat.clog 2 r.a.B:ℝ)*I := by unfold I; positivity
  unfold t at h1 h2
  unfold I at h2 h3 ⊢
  unfold b hierarchyFactor
  linarith [Nat.cast_nonneg (α := ℝ) (iso p (step r j) N j)]

end Orient.Rec
