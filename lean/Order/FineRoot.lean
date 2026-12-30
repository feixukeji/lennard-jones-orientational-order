import Order.ForwardDisc
import Order.SmallRoots

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

private lemma half_columns_bound {a b : Plane} (ha : ‖a‖ ≤ 1.3 + 1.3) (hb : ‖b‖ ≤ 1.3 + 1.3) :
    ‖(2 : ℝ)⁻¹ • columns a b‖ ≤ 5 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
    columns, Prod.norm_def]
  dsimp only
  refine max_le (by linarith only [ha]) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith only [ha, hb, show 1 ≤ Real.sqrt 3 from Real.one_le_sqrt.mpr (by norm_num)]

private lemma grad_edge_bound (P : Patch) (o : Lattice) {s : ℕ} (hs : 0 < s)
    (edge : ∀ v w, hd (v - o) ≤ 2*s → hd (w - o) ≤ 2*s → hex (w - v) = 1 →
      ‖P w - P v‖ ≤ 1.3) :
    ‖grad P s o‖ ≤ 5 := by
  have bound (i : ℕ) (hi : i ∈ Finset.range s) (k : ℕ) (hk : k ∈ Finset.range s) :
      ‖Concrete.cell P (o + ((i : ℤ), (k : ℤ)))‖ ≤ 5 := by
    let v := o + ((i : ℤ), (k : ℤ))
    have corners : hd (v - o) ≤ 2*s ∧ hd (v + (1,0) - o) ≤ 2*s ∧
        hd (v + (0,1) - o) ≤ 2*s ∧ hd (v + (1,1) - o) ≤ 2*s := by
      rw [Finset.mem_range] at hi hk
      simp only [v, hd, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, max_le_iff]
      omega
    obtain ⟨m, x, y, z⟩ := corners
    have a := edge _ _ m x (by rw [add_sub_cancel_left]; decide)
    have b := edge _ _ y z (by rw [add_sub_add_left_eq_sub]; decide)
    have c := edge _ _ m y (by rw [add_sub_cancel_left]; decide)
    have d := edge _ _ x z (by rw [add_sub_add_left_eq_sub]; decide)
    exact half_columns_bound ((norm_add_le _ _).trans (add_le_add a b))
      ((norm_add_le _ _).trans (add_le_add c d))
  rw [grad, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i ∈ Finset.range s, ∑ _k ∈ Finset.range s, (5 : ℝ) :=
      norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ (bound i hi)
    _ = (s : ℝ)^2 * 5 := by simp [pow_two, mul_assoc]

theorem fine_root {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}
    (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (nr : Q = Code.root (vertices r j p X) p Q) :
    side (r.a.M j) Q * ‖fine r j p X Q‖ ≤ 10*Code.threshold r.a := by
  let u := side (r.a.M j) Q
  let s := fineSide u
  let o := origin r j p X Q
  let P := forward r j p Q X
  have hu : 10000 ≤ u := R.threshold.trans (vertex_reg q).2
  have sp : 0 < s := Nat.floor_pos.mpr (by linarith only [hu] : 1 ≤ u/100)
  have size : (s : ℝ) ≤ u/100 := Nat.floor_le (by linarith only [hu])
  have inside (v : Lattice) (hv : hd (v - o) ≤ 2*s) :
      P v ∈ localSet p Q (support p X) ∧ Code.atlas r j p Q X (P v) = v := by
    have upper := norm_ev_le_hd (v - o)
    unfold ev at upper
    rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at upper
    have dist := (le_of_mul_le_mul_left upper aLJ_pos).trans (Nat.cast_le.mpr hv)
    push_cast at dist
    have centre : ‖triPoint 1 o - drawn r j p X Q‖ ≤ 2 := origin_dist r j p X Q
    have close : ‖triPoint 1 v - drawn r j p X Q‖ ≤ 1.5*u := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 o) _).trans ?_
      rw [triPoint_sub]
      linarith only [dist, centre, size, hu]
    have m := forward_mem R hx pr hs q close
    exact ⟨m.1, m.2.1⟩
  have bound : ‖fine r j p X Q‖ ≤ 5 := by
    refine grad_edge_bound P o sp ?_
    intro v w hv hw e
    obtain ⟨mv, ev⟩ := inside v hv
    obtain ⟨mw, ew⟩ := inside w hw
    have sl := leaf_slice R hx pr (vertex_reg q) mv
    have near := (sl.edges _ mv _ mw).mpr (by rwa [ev, ew])
    have le : r.spacing j ≤ 1 := R.spacing.trans (Vib.spacing_le_one (hn _) r.a.w.hm)
    linarith only [near.2, le]
  refine (mul_le_mul_of_nonneg_left bound (by linarith only [hu] : 0 ≤ u)).trans ?_
  have root : u ≤ 2 * Code.threshold r.a := root_size R hx q nr
  linarith only [root]

end Orient.Rec.Fibre
