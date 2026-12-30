import Orient.Rec.Fibre.Small

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

private lemma hex_le_twice_norm (v : Lattice) : (hex v : ℝ) ≤ 2*‖triPoint 1 v‖ := by
  have h := hd_le_norm_ev v
  unfold ev at h
  rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at h
  have b : Real.sqrt 3 / 2 * hd v ≤ ‖triPoint 1 v‖ := by
    apply le_of_mul_le_mul_left _ aLJ_pos
    linarith only [h]
  have hs : 1 ≤ Real.sqrt 3 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by positivity)
  rw [show hex v = hd v by unfold hex rad hd; rw [max_assoc]]
  linarith only [b, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (hd v))]

theorem index_ball (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (reg : Code.Regular r j p X Q)
    {x : Plane} (mx : x ∈ localSet p Q (support p X))
    (center : ‖x-ctr p Q‖ ≤ 2*width p Q)
    (v : Lattice) (hv : ‖triPoint 1 v-triPoint 1 (Code.atlas r j p Q X x)‖ ≤
      side (r.a.M j) Q/32) :
    ∃ z ∈ localSet p Q (support p X), Code.atlas r j p Q X z = v := by
  let u := side (r.a.M j) Q
  let s := ⌊u/32⌋₊
  have hu : 10000 ≤ u := R.threshold.trans reg.2
  have hs : (s:ℝ) ≤ u/32 := Nat.floor_le (by linarith)
  have inner : ∀ y ∈ support p X, ‖y-x‖ ≤ 1.3*r.spacing j*(4*(s:ℝ)+1) →
      y ∈ localSet p Q (support p X) := by
    intro y my d
    have radius : 1.3*(4*(s:ℝ)+1) ≤ u/4 := by linarith
    have w : u*r.spacing j = width p Q := side_eq hx.1 Q
    have dy : ‖y-x‖ ≤ width p Q/4 := by
      linarith only [d, w, mul_le_mul_of_nonneg_right radius (spacing_pos hx).le]
    have t := (norm_sub_le_norm_sub_add_norm_sub y x (ctr p Q)).trans (add_le_add dy center)
    refine ⟨my, (gauge_bound p _).trans ?_⟩
    rw [mul_div_assoc]
    unfold width at t
    linarith only [t]
  let i := v - Code.atlas r j p Q X x
  have hi : i ∈ ball (4*s+1) := by
    rw [triPoint_sub] at hv
    have hv' : ‖triPoint 1 i‖ ≤ u/32 := hv
    have lo : u/32 < (s:ℝ)+1 := Nat.lt_floor_add_one _
    have b : (hex i : ℝ) ≤ 4*(s:ℝ)+1 := by
      linarith only [hex_le_twice_norm i, hv', lo, hu]
    exact in_ball.mpr (by exact_mod_cast b)
  have sl := leaf_slice R hx pr reg mx
  obtain ⟨_, P, _, _, spec⟩ := sl.gate mx inner (R.frozen hx 0)
  obtain ⟨mem, eq, _⟩ := spec i hi
  exact ⟨P i, mem, eq.trans (add_sub_cancel _ _)⟩

end Orient.Rec.Fibre
