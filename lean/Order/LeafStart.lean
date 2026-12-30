import Order.ChartWindow
import Order.ShellLeaf

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code Fibre

private lemma leaf_shift_frame {p : Period} {X : Cloud} {l : ℝ} {s : ℕ} {P : Patch}
    (h : Frame (support p X) l s P) (w : Lattice) :
    Frame (support p X) l s (fun x => P x+p.shift w) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simpa only [p.shift_neg,sub_neg_eq_add] using shifted_support (h.mem x hx) (-w)
  · intro x hx
    constructor
    · intro k
      simp only [fan,add_sub_add_right_eq_sub]
      exact (h.spokes x hx).length k
    intro k
    simp only [fan,add_sub_add_right_eq_sub]
    exact (h.spokes x hx).step k
  intro x hx y hy ne dist
  obtain ⟨k,e⟩ := h.full x hx _ (shifted_support hy w)
    (fun eq => ne (sub_eq_iff_eq_add.mp eq)) (by rw [sub_right_comm,sub_sub]; exact dist)
  exact ⟨k,eq_sub_iff_add_eq.mp e⟩

theorem leaf_start {r : Run} {j i : ℕ} {p : Period} {X : Cloud} {c : Plane}
    {N : ℕ → Finset Plane} {B : Book}
    (ct : Context r j B) (hr : LargeR r.a) (hx : r.admissible j p X)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (mem : (i,c) ∈ allRings r j p X N)
    (dense : ¬vacant r j p X (i,c))
    (size : 1000*Code.threshold r.a ≤ (r.a.R i:ℝ)) :
    ∃ Q ∈ vertices r j p X, ∃ w : Lattice,
      let u := side (r.a.M j) Q
      let d := (r.a.R i:ℝ)*r.spacing j
      let P := fun x => forward r j p Q X (origin r j p X Q+x) + p.shift w
      (r.a.R i:ℝ) ≤ 100*u ∧ 10*u ≤ (r.a.R i:ℝ) ∧
      1.6*d ≤ ‖P 0-c‖ ∧ ‖P 0-c‖ ≤ 2.4*d ∧
      Frame (support p X) (r.spacing j) (fineSide u) P := by
  obtain ⟨Q,q,w,lo,hi,inner,outer⟩ := shell_leaf ct.ready hr hx net mem dense size
  let u := side (r.a.M j) Q
  let d := (r.a.R i:ℝ)*r.spacing j
  let o := origin r j p X Q
  let A := forward r j p Q X
  have big : 10000 ≤ u := ct.ready.threshold.trans (vertex_reg q).2
  have bound (x : Lattice) (m : x ∈ Concrete.ball (4*fineSide u+1)) :
      ‖triPoint 1 (o+x)-drawn r j p X Q‖ ≤ 1.4*u := by
    have radius : (rad x:ℝ) ≤ 4*(fineSide u:ℝ)+1 := by
      exact_mod_cast (le_max_left _ _ : rad x ≤ hex x).trans (in_ball.mp m)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (triPoint 1 o) _).trans ?_
    rw [triPoint_sub,add_sub_cancel_left]
    linarith only [origin_dist r j p X Q,(Swap.Str.tri_bounds one_pos x).2,radius,upper_side big,big]
  have star (x : Lattice) (m : x ∈ Concrete.ball (4*fineSide u+1)) :=
    forward_star ct.ready hx (ct.pred _ _ hx) (ct.prec _ _ hx).small q (bound x m)
  have center : ‖A (o+0)+p.shift w-(ctr p Q+p.shift w)‖ ≤ 0.2*d := by
    rw [add_sub_add_right_eq_sub]
    have near : ‖A (o+0)-ctr p Q‖ ≤ 1.52*Fibre.width p Q := (star 0 (zero_mem _)).2.2.1
    have small := mul_le_mul_of_nonneg_right hi (spacing_pos hx).le
    rw [mul_assoc,side_eq hx.1 Q] at small
    change 10*Fibre.width p Q ≤ d at small
    linarith only [near,small,width_pos p Q]
  have gap := abs_norm_sub_norm_le (A (o+0)+p.shift w-c) (ctr p Q+p.shift w-c)
  rw [sub_sub_sub_cancel_right] at gap
  obtain ⟨left,right⟩ := abs_le.mp (gap.trans center)
  refine ⟨Q,q,w,lo,hi,?_,?_,?_⟩
  · linarith only [inner,left]
  · linarith only [outer,right]
  have atSite (x : Lattice) (m : x ∈ Concrete.ball (4*fineSide u)) :=
    star x (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp m)))
  have fans (x : Lattice) : fan (fun z => A (o+z)) x = fan A (o+x) := by
    funext k
    simp only [fan,add_assoc]
  refine leaf_shift_frame (P := fun z => A (o+z)) ?_ w
  refine ⟨fun x m => (star x m).1.1,?_,?_⟩
  · intro x m
    rw [fans]
    exact (atSite x m).2.2.2.2
  intro x m y hy ne dist
  obtain ⟨localMem,_,_,points,sp⟩ := atSite x m
  have sl := leaf_slice ct.ready hx (ct.pred _ _ hx) (vertex_reg q) localMem
  have cy := cyclic_of_short sl.pos (sl.good _ localMem) sl.small (sp.weaken sl.pos) points
  rw [fans]
  exact cy.1 y hy ⟨ne,by linarith only [dist,sl.pos]⟩

end Orient.Rec
