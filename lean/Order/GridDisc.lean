import Order.GridOverlap
import Orient.Rec.Fibre.Factor
import Orient.Rec.Fibre.Slice
import Orient.Vib.Gra.InChart

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete Fibre

structure LocalChart (S : Set Plane) (l : ℝ) (n : ℕ) (v : Lattice) (P : Patch) : Prop where
  frame : Frame S l n (fun u => P (v+u))
  inj : Set.InjOn (fun u => P (v+u)) ↑(Concrete.ball (4*n+1))
  covers : ∀ y ∈ S, ‖y-P v‖ ≤ n*l/100 → ∃ u, hex (u-v) ≤ n/4 ∧ P u = y

theorem grid_disc {S : Config} {x : Plane} {l q : ℝ} {n : ℕ}
    (hn : 12 ≤ n) (hl : 0 < l) (hq : 0 < q) (small : q ≤ 1/1000)
    (cover : Vib.TightCoverage q) (hx : x ∈ S.val)
    (good : ∀ y ∈ S.val, ‖y-x‖ ≤ 40*n*l → Good l q S.val y) :
    ∃ P : Patch, P 0 = x ∧ LocalChart S.val l n 0 P := by
  have big : (12:ℝ) ≤ n := by exact_mod_cast hn
  have scale := mul_le_mul_of_nonneg_right big hl.le
  have outer (y) (hy : y ∈ Vib.disc S x l (4*(10*n))) : Good l q S.val y := by
    apply good y hy.1
    rw [← dist_eq_norm]
    exact (Metric.mem_closedBall.mp hy.2).trans_eq (by ring)
  obtain ⟨c, precise⟩ := cover S x l (10*n) hl (by linarith only [big]) hx outer
  have root : c.atIndex 0 = x := c.at_root ⟨hx, Metric.mem_closedBall_self (by positivity)⟩
  have sl : Slice S.val (Vib.disc S x l (10*n)) l q c.index := by
    refine ⟨hl, small, ?_, c.inj, c.edges, c.ccw⟩
    intro y hy
    apply good y hy.1
    rw [← dist_eq_norm]
    linarith only [Metric.mem_closedBall.mp hy.2, scale, hl]
  have hit (v) (hv : v ∈ Concrete.ball (4*n+1)) :
      c.atIndex v ∈ Vib.disc S x l (10*n) ∧ c.index (c.atIndex v) = v ∧
        ‖c.atIndex v-x‖ ≤ 9*n*l := by
    have r : (rad v:ℝ) ≤ 4*n+1 := by
      exact_mod_cast (le_max_left _ _ : rad v ≤ hex v).trans (in_ball.mp hv)
    have size : ‖triPoint 1 v‖ ≤ 8*n := by
      linarith only [(Swap.Str.tri_bounds one_pos v).2, r, big]
    obtain ⟨m, e⟩ := c.image (a := v) (by linarith only [size, big])
    refine ⟨m, e, ?_⟩
    have err := precise _ m
    rw [e, norm_sub_rev] at err
    have bound := (norm_le_norm_sub_add _ _).trans (add_le_add err size)
    rw [LinearIsometryEquiv.norm_map, Vib.unit_norm hl] at bound
    exact (div_le_iff₀ hl).mp (bound.trans (by linarith only [big]))
  have cyc (v) (hv : v ∈ Concrete.ball (4*n)) :
      Cyclic l q S.val (c.atIndex v) (fan c.atIndex v) := by
    obtain ⟨m, e, radius⟩ := hit v (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv)))
    refine sl.cyclic m ?_ (fun i => (hit _ (step_mem hv i)).1)
      (fun i => by rw [fan, (hit _ (step_mem hv i)).2.1, e])
    intro y hy near
    refine ⟨hy, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (c.atIndex v) _).trans ?_
    linarith only [radius, near.2, scale, hl]
  refine ⟨c.atIndex, root, ?_, ?_, ?_⟩
  · simp only [zero_add]
    refine ⟨fun v hv => (hit v hv).1.1, fun v hv =>
      spokes_of_err hl hq.le (by linarith only [small]) (cyc v hv).2, ?_⟩
    intro v hv y hy ne d
    exact (cyc v hv).1 y hy ⟨ne, by linarith only [d, hl]⟩
  · intro v hv w hw eq
    simp only [zero_add] at eq
    exact (hit v hv).2.1.symm.trans ((congrArg c.index eq).trans (hit w hw).2.1)
  intro y hy d
  rw [root] at d
  have m : y ∈ Vib.disc S x l (10*n) := by
    refine ⟨hy, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    linarith only [d, scale, hl]
  refine ⟨c.index y, ?_, c.retrieve m⟩
  rw [sub_zero]
  have size : ‖triPoint 1 (c.index y)‖ ≤ (n:ℝ)/50 := by
    refine (norm_le_norm_sub_add _ (rotP c.angle (Vib.units l x y))).trans ?_
    rw [LinearIsometryEquiv.norm_map, Vib.unit_norm hl]
    have dy : ‖y-x‖/l ≤ (n:ℝ)/100 := (div_le_iff₀ hl).mpr (by linarith only [d])
    linarith only [precise y m, dy]
  have r : 25*rad (c.index y) ≤ n := by
    exact_mod_cast (show 25*(rad (c.index y):ℝ) ≤ n by
      linarith only [(Swap.Str.tri_bounds one_pos (c.index y)).1, size])
  simp only [hex, rad] at r ⊢
  omega

end Orient.Rec
