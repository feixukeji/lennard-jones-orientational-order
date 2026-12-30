import Order.ChartStep
import Order.FrameCompare
import Order.MissingChart

/-! The physical annulus used to construct a common chart. All discs
in this file use lifts relative to the same fixed particle. -/
noncomputable section
open LJ LJ.Local Finset Real MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

def walkRadius (R : ℕ) := R/512
def walkZone (R : ℕ) := shell (R/2-2) (7*R+2)
def alongBand (R : ℕ) (l : ℝ) (c x : Plane) :=
  (R:ℝ)*l/6 ≤ ‖x-c‖ ∧ ‖x-c‖ ≤ 14*R*l

lemma large_walk {a : Params} (hr : LargeR a) (i : ℕ) : 1000000 ≤ a.R i := by
  exact_mod_cast (show (1000000:ℝ) ≤ a.R i by linarith only [(hr i).2])

lemma walk_bounds {R : ℕ} (hr : 1000000 ≤ R) :
    12 ≤ walkRadius R ∧ 512*walkRadius R ≤ R ∧ R ≤ 513*walkRadius R := by
  unfold walkRadius
  omega

lemma short_sep {p : Period} {c x : Plane} (size : 2*‖x-c‖ ≤ p.L) :
    sepDist p c x = ‖x-c‖ := by
  rw [p.sep_symm]
  refine le_antisymm (p.sep_le_norm _ _) ?_
  apply le_ciInf
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have h := norm_sub_norm_le (p.shift w) (-(x-c))
  rw [norm_neg,sub_neg_eq_add,add_comm (p.shift w)] at h
  linarith only [h,size,p.shift_lower hw]

lemma band_dist {R : ℕ} {l : ℝ} {c x y : Plane} (hl : 0 < l) (h : alongBand R l c x)
    (near : ‖y-x‖ ≤ 40*(walkRadius R:ℝ)*l) :
    R*l/16 ≤ ‖y-c‖ ∧ ‖y-c‖ ≤ 15*R*l := by
  have d : 512*(walkRadius R:ℝ) ≤ R := by
    exact_mod_cast (show 512*walkRadius R ≤ R by unfold walkRadius; omega)
  have t := mul_le_mul_of_nonneg_right d hl.le
  have a := norm_sub_le_norm_sub_add_norm_sub x y c
  rw [norm_sub_rev x y] at a
  constructor <;> linarith only [h.1,h.2,near,t,a,norm_sub_le_norm_sub_add_norm_sub y x c,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hl.le]

namespace LocalChart
variable {v w : Lattice} {S : Set Plane} {l : ℝ} {P : Patch} {n : ℕ}

lemma here (h : LocalChart S l n v P) : P v ∈ S := by
  simpa only [add_zero] using h.frame.mem 0 (Fibre.zero_mem _)

lemma at_site (h : LocalChart S l n v P) (d : hex (w-v) ≤ 4*n+1) : P w ∈ S := by
  simpa only [add_sub_cancel] using h.frame.mem _ (Fibre.in_ball.mpr d)

lemma distance (h : LocalChart S l n v P) (hl : 0 < l) (d : hex (w-v) ≤ 4*n+1) :
    ‖P w-P v‖ ≤ 1.1*l*hex (w-v) := by
  simpa only [add_zero,add_sub_cancel] using frame_distance hl h.frame d

lemma facts (h : LocalChart S l n v P) (hn : 12 ≤ n) (hl : 0 < l)
    (m : w ∈ gridBox v (n+1)) :
    P w ∈ S ∧ ‖P w-P v‖ ≤ 40*n*l ∧ (∀ i, Fibre.fan P w i ∈ S) ∧
      Fibre.Spokes l (P w) (Fibre.fan P w) 0.003 := by
  have d : hex (w-v) ≤ 4*n := by
    have := grid_mem.mp m
    unfold hex rad at *
    omega
  have k := Fibre.in_ball.mpr d
  refine ⟨h.at_site (Nat.le_succ_of_le d),(h.distance hl (Nat.le_succ_of_le d)).trans ?_,
    fun i => ?_,?_⟩
  · have bound : (hex (w-v):ℝ) ≤ 4*n := by exact_mod_cast d
    linarith only [mul_le_mul_of_nonneg_left bound hl.le,
      mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) n)]
  · simpa only [Fibre.fan,← add_assoc,add_sub_cancel] using h.frame.mem _ (Fibre.step_mem k i)
  have e : Fibre.fan (fun x => P (v+x)) (w-v) = Fibre.fan P w := by
    funext i
    simp only [Fibre.fan,← add_assoc,add_sub_cancel]
  simpa only [e,add_sub_cancel] using h.frame.spokes _ k

lemma square_inj (h : LocalChart S l n v P) (hn : 12 ≤ n) :
    Set.InjOn P ↑(gridBox v (n+1)) := by
  have inside {x} (m : x ∈ gridBox v (n+1)) : x-v ∈ Concrete.ball (4*n+1) := by
    have := grid_mem.mp m
    simp only [Fibre.in_ball,hex,rad] at this ⊢
    omega
  intro x hx y hy eq
  exact sub_left_inj.mp (h.inj (inside hx) (inside hy) (by simpa only [add_sub_cancel]))
end LocalChart

variable {r : Run} {i j : ℕ} {c : Plane} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}
  {B : Book} {b : Record} {γ : ℝ} {z : b.Space} {v : Lattice} {P : Patch}

lemma shell_room (R : Fibre.Ready r j) (hx : r.admissible j p X) (hij : i < j) :
    200*(r.a.R i:ℝ)*r.spacing j ≤ p.L := by
  have hb : 1 < r.a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h : 2*r.a.R i ≤ r.a.R j := by
    have a : r.a.R (i+1) ≤ r.a.R j := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 0 < r.a.B) hij)
    refine le_trans ?_ a
    rw [mul_comm 2,Params.R,Params.R,pow_succ r.a.B i,← mul_assoc]
    exact Nat.mul_le_mul_left _ hb
  rw [hx.1,Params.M,Nat.cast_mul,Nat.cast_ofNat]
  have b : 2*(r.a.R i:ℝ) ≤ r.a.R j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (by linarith only [b]) (spacing_pos hx).le

lemma shell_range (R : Fibre.Ready r j) (hx : r.admissible j p X) (hij : i < j)
    {x y : Plane} (h : alongBand (r.a.R i) (r.spacing j) c x)
    (near : ‖y-x‖ ≤ 40*(walkRadius (r.a.R i):ℝ)*r.spacing j) :
    16*step r j i ≤ sepDist p c y ∧ sepDist p c y ≤ 50000*step r j i ∧ ‖y-c‖ ≤ p.L/10 := by
  obtain ⟨a,b⟩ := band_dist (spacing_pos hx) h near
  have size := shell_room R hx hij
  have large : ‖y-c‖ ≤ p.L/10 := by linarith only [size,b,p.pos]
  rw [short_sep (by linarith only [large,p.pos]),step]
  exact ⟨by linarith only [a,norm_nonneg (y-c)],by linarith only [b,norm_nonneg (y-c)],large⟩

lemma shell_disc (R : Fibre.Ready r j) (hr : LargeR r.a) (hx : r.admissible j p X)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (mem : (i,c) ∈ allRings r j p X N) (cover : Vib.TightCoverage (r.a.tol j))
    {x : Plane} (m : x ∈ support p X) (a : alongBand (r.a.R i) (r.spacing j) c x) :
    ∃ P : Patch, P 0 = x ∧ LocalChart (support p X) (r.spacing j) (walkRadius (r.a.R i)) 0 P := by
  have t := R.frozen hx 0
  have hb : 1 < r.a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hij,hc⟩ := in_rings.mp mem
  refine grid_disc (S := p.lift (points X)) (walk_bounds (large_walk hr i)).1
    (spacing_pos hx) t.lo (by linarith only [t.hi,t.small]) cover m ?_
  intro y hy near
  obtain ⟨lo,hi,_⟩ := shell_range R hx hij a near
  obtain ⟨u,hu,eq⟩ := support_wrap (X := X) (p := p) hy
  apply unwrapped_good (X := X) (p := p) hy
  have e : sepDist p c u.1 = sepDist p c y := by
    rw [eq,← p.sep_wrap c (p.wrap y),p.wrap_eq (p.wrap_spec y).1,p.sep_wrap]
  rw [← eq]
  exact (clean_band hx hb hr net hij.le hc _ hu (by linarith only [e,lo,net.pos i])
    (by linarith only [e,hi,net.pos i])).2.2

theorem shell_fit {C : ℝ} (hc : 0 < C) (rig : Fibre.Mesh.DiscreteRigidity C)
    (R : Fibre.Ready r j) (hr : LargeR r.a) (hx : r.admissible j p X) (hij : i < j)
    (src : Discrete r j B γ p X b) (rel : b.rel p r.a.ε b.lift z)
    (ha : r.a.analytic ≤ 1/1000) (pin : c ∈ b.K) (dom : c ∈ p.domain)
    (h : LocalChart (support p X) (r.spacing j) (walkRadius (r.a.R i)) v P)
    (a : alongBand (r.a.R i) (r.spacing j) c (P v)) :
    let E := bandError r j p (b.placed p z) (i,c)
    ∃ θ, gridEnergy (movingPatch p b P z-idealMotion 0 θ (r.spacing j)) v (walkRadius (r.a.R i)) ≤
      (√(576*C)*√E)^2 := by
  have hn := (walk_bounds (large_walk hr i)).1
  have f {w} (m : w ∈ gridBox v (walkRadius (r.a.R i)+1)) := h.facts hn (spacing_pos hx) m
  have g := grid_measured R hx src rel ha pin dom (P := P) (i := i) (fun w m => by
    obtain ⟨u,dist,t⟩ := f m
    obtain ⟨lo,hi,_⟩ := shell_range R hx hij a dist
    exact ⟨u,lo,hi,t⟩) (h.square_inj hn)
    (fun _ m => (shell_range R hx hij a (f m).2.1).2.2)
  obtain ⟨θ,_,fit⟩ := grid_fit hc rig (spacing_pos hx)
    (old_spacing R hij (spacing_pos hx)).2.2.1 (band_nn ..) g
  exact ⟨θ,fit⟩

end Orient.Rec
