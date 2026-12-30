import Order.ForestCode

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell} {x : Plane}

private lemma chart_centre_bound {d : Lattice × ℤ} {v : Plane → Lattice}
    (hx : r.admissible j p X) (hs : prec r.a ≤ 1/1000)
    (pred : predicts r j p Q (support p X) d v) (h : x ∈ localSet p Q (support p X)) :
    dist (triPoint 1 (v x)) (predict r.a (side (r.a.M j) Q) d 0) ≤ 7 * (r.a.M j : ℝ) := by
  let u := side (r.a.M j) Q
  let P := predict r.a u d
  let z := (r.spacing j)⁻¹ • (x - ctr p Q)
  have err : dist (triPoint 1 (v x)) (P z) ≤ 10 * prec r.a * u := by
    rw [dist_eq_norm]
    exact pred.2.2.1 x h
  have local_bound : dist (P z) (P 0) ≤ 6 * u := by
    simp only [P, predict, dist_eq_norm, add_sub_add_left_eq_sub, map_zero, sub_zero,
      LinearIsometryEquiv.norm_map]
    exact local_dist hx h
  refine (dist_triangle _ (P z) _).trans ((add_le_add err local_bound).trans ?_)
  have hu : 0 ≤ u := by unfold u side; positivity
  have upper : u ≤ r.a.M j := side_le _ _
  linarith only [upper, mul_le_mul_of_nonneg_right hs hu]

theorem chart_radius (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (m : Q ∈ vertices r j p X)
    (h : x ∈ localSet p Q (support p X)) :
    ‖triPoint 1 (Code.atlas r j p Q X x)‖ ≤
      20 * ((vertices r j p X).card + 1 : ℝ) * (r.a.M j : ℝ) := by
  let V := vertices r j p X
  let C (A : Cell) := predict r.a (side (r.a.M j) A) (charts r j p X A).1 0
  have hm : 1 ≤ (r.a.M j : ℝ) := by
    have pos : 0 < (r.a.M j : ℝ) * r.spacing j := hx.1 ▸ p.pos
    have nz : r.a.M j ≠ 0 := fun e => by simp [e] at pos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
  have close (A) (a : A ∈ V) (y) (hy : y ∈ localSet p A (support p X)) :
      dist (triPoint 1 ((charts r j p X A).2 y)) (C A) ≤ 7 * (r.a.M j : ℝ) :=
    chart_centre_bound hx hs (pr.2 A a).1 hy
  -- The path to the root visits every smaller depth. Each step uses a
  -- shared label and costs at most the diameter of the current chart.
  have path (n : ℕ) : ∀ A ∈ V, depth V p A = n →
      Finset.range n ⊆ V.image (depth V p) ∧
      ∀ y ∈ localSet p A (support p X), ‖triPoint 1 ((charts r j p X A).2 y)‖ ≤
        20 * ((n : ℝ) + 1) * (r.a.M j : ℝ) := by
    induction n with
    | zero =>
      intro A a d
      have atRoot : A = root V p A := by
        have w := (shortest (p := p) a).1
        rw [d] at w
        exact w
      have anchor : ‖C A‖ ≤ 2 + 10 * prec r.a * side (r.a.M j) A := (pr.2 A a).2 atRoot
      refine ⟨by simp, fun y hy => ?_⟩
      have near := close A a y hy
      rw [dist_eq_norm] at near
      refine (norm_le_norm_sub_add _ (C A)).trans ((add_le_add near anchor).trans ?_)
      have hu : 0 ≤ side (r.a.M j) A := by unfold side; positivity
      rw [Nat.cast_zero]
      linarith only [hm, side_le (r.a.M j) A, mul_le_mul_of_nonneg_right hs hu]
    | succ n ih =>
      intro A a d
      have nr : A ≠ root V p A := by
        intro e
        have := (shortest (p := p) a).2 0 e
        omega
      obtain ⟨adj, step⟩ := parent_step a nr
      have dp : depth V p (parent V p A) = n := Nat.succ.inj (step.trans d)
      obtain ⟨span, prev⟩ := ih _ adj.2.1 dp
      refine ⟨?_, fun y hy => ?_⟩
      · rw [Finset.range_add_one]
        exact Finset.insert_subset (Finset.mem_image.mpr ⟨_, adj.2.1, dp⟩) span
      obtain ⟨z, hz⟩ := (pr.1 A a nr).1
      have base := prev _ hz.2
      rw [← (pr.1 A a nr).2 z hz] at base
      have diam := (dist_triangle_right _ _ _).trans
        (add_le_add (close A a y hy) (close A a z hz.1))
      rw [dist_eq_norm] at diam
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add diam base).trans ?_)
      rw [Nat.cast_succ]
      linarith only [hm]
  obtain ⟨span, bound⟩ := path _ Q m rfl
  have dn := (Finset.card_le_card span).trans Finset.card_image_le
  rw [Finset.card_range] at dn
  unfold Code.atlas
  refine (bound x h).trans ?_
  gcongr

end Orient.Rec.Fibre
