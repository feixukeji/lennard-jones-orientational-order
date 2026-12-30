import Order.VolumeBranches

/-! At a near deletion compare the two endpoint values separately.
Otherwise the first operation is taken on the full face, keeping a
far deletion inside the exponential. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Side
open Concrete Swap.Jet Thin Flow Aligned

variable {r : Run} {j k : ℕ} {d : Disc} {u : Plane} {t B sign : ℝ}
  {x : Args k} {σ : Fin k → Bits} {o : Op k} {i : Flow.Index} {b : Bool}
  {v : Sample (r.a.topBit j+1)}

lemma difference_face (r : Run) (j : ℕ) (p : Period) (t : ℝ) (e : Plane ≃ᵢ Plane)
    (b : Bool) (u : Plane) (x : Args k) (σ : Fin k → Bits) (m : Fin k)
    (i : Flow.Index) (v : Sample (r.a.topBit j+1)) :
    valueAt r j p t e b u x σ (m,none) i v =
      piece r j p t e b u x σ i v Finset.univ ∅ [] -
      piece r j p t e b u x σ i v (Finset.univ.erase m) ∅ [] := by
  simp only [valueAt,frame,piece,cutTerm,mixed,vertex_full]

lemma whole (r : Run) (j : ℕ) (p : Period) (t : ℝ) (e : Plane ≃ᵢ Plane)
    (b : Bool) (u : Plane) (x : Args k) (σ : Fin k → Bits) (o : Op k)
    (i : Flow.Index) (v : Sample (r.a.topBit j+1)) :
    valueAt r j p t e b u x σ o i v =
      piece r j p t e b u x σ i v Finset.univ (deletions [o]) [o] :=
  (at_full ..).symm

lemma marks (o : Op k) {n : Fin k} : n ∈ deletions [o] ↔ (n,none) = o :=
  deletion_mem.trans List.mem_singleton

lemma pointwise (rates : matchingRates r j) (energy : volumeEnergy r j)
    (hp : r.a.radius j ≤ d.p.L) (hq : r.a.radius j ≤ d.q.L) (he : handed d.e b)
    (η : 0 < r.a.η) (rn : 1 ≤ (r.a.R j:ℝ)) (vn : 1 ≤ r.B₀ j)
    (left : decomposes r j d.p t) (right : decomposes r j d.q t)
    (ht : t ∈ Icc (0:ℝ) 1) (bn : 0 ≤ B) (ctl : control r j d (r.flow j t) B)
    (ok : admissible r j d x σ o) (hu : u ∈ common r.a j d) (hs : |sign| = 1)
    (m : fits r j (full σ x) i)
    (ha : ∀ a ∈ cloud v, a.1 ∈ Metric.closedBall u (nearRadius r.a j)) :
    sign * (valueAt r j d.p t ident false u x σ o i v - valueAt r j d.q t d.e b u x σ o i v) ≤
      64 * (Flow.factor r.a)^6 *
        (amountAt r j d.p t ident false u x σ o i v + amountAt r j d.q t d.e b u x σ o i v) *
        compareCharge r j d t B sign x σ o u := by
  have h {I F l s} := two_pieces (I := I) (F := F) (l := l) (s := s)
    rates energy hp hq he η rn vn left right ht bn ctl ok hu hs m ha
  by_cases far : ∀ n ∈ deletions [o], nearRadius r.a j < ‖x n-u‖
  · rw [whole,whole]
    refine (h (missing o) (Finset.Subset.refl _) far (.inl rfl) hs ?_).trans ?_
    · intro _
      exact ⟨rfl,rfl,fun e => (marks o).mpr (Prod.ext rfl e.symm)⟩
    have := charge_nn bn (gap_nn ctl ok hs) u
    have wn := add_nonneg (amount_nn r j d.p t ident false u x σ o i v)
      (amount_nn r j d.q t d.e b u x σ o i v)
    gcongr
    norm_num
  push Not at far
  obtain ⟨n,mn,near⟩ := far
  obtain rfl := (marks o).mp mn
  have a := h (missing _) (Finset.empty_subset _) (by simp) (.inr ⟨rfl,near⟩) hs (by simp)
  have c := h (erased n) (Finset.empty_subset _) (by simp) (.inr ⟨rfl,near⟩)
    (show |-sign| = 1 by rw [abs_neg,hs]) (by simp)
  rw [difference_face,difference_face]
  linarith only [a,c]

end Orient.Evo.Volume.Side
