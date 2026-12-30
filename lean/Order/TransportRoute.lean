import Order.FollowRoute
import Order.DiscOrientation

/-! Transport along the actual physical path. The reversal changes the
signs of both the transverse component and the accumulated twist. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.DiscFrame
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {i : Fin b.free}
    {c : AtRoot p b y l u i} {f : Fans b p y l} (d : DiscFrame c f) (g : MovingFrame f)
    (v : Route b) (a : Fin 6) (s : Bool)

lemma along_step (len : (v.n:ℝ) ≤ 3/5*u) (j : ℕ) (hj : j ≤ v.n) :
    let path := g.oriented v s
    let e := d.initial v a s
    let S := symmetry a s
    let r := fun k => S.σ (v.position k)
    S.Q (path.d j + path.u e j) =
      d.axes g.angle (r j) (l⁻¹ • (c.atIndex (r (j+1)) - c.atIndex (r j))) := by
  intro path e S r
  let k := indexDir a s (v.spoke j)
  let w := d.directed (r j) k
  have next : r (j+1) = r j + eu k := v.next a s j
  have prev : path.perm j e = w := d.follow v a s g len j hj
  have atD : S.Q (path.d j) = pt (eu k) := symmetry_eu _ _ _
  have edge : c.atIndex (r (j+1)) - c.atIndex (r j) = f.step w := by
    rw [next]; exact (d.step _ (inside v a s len j hj) k).symm
  have dir : d.axes g.angle (r j) (Fans.direction g.angle w) = pt (eu k) :=
    d.axes_step g.angle _ _
  rw [edge,f.direction_edge g.angle w,map_add (d.axes g.angle (r j)),
    map_smul,map_smul,d.axes_normal,dir]
  rw [PathData.u,prev,map_add,map_add,map_smul,map_smul]
  have normal : S.Q (rotJ (path.d j)) = signed s 1 • rotJ (S.Q (path.d j)) :=
    symmetry_normal a s _
  rw [normal,atD]
  change pt (eu k) + (f.alpha g.angle w • pt (eu k) +
    signed s (f.gamma g.angle w) • signed s 1 • rotJ (pt (eu k))) = _
  cases s <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> module

lemma transported (tw : g.twist = f.rotation g.angle) (len : (v.n:ℝ) ≤ 3/5*u)
    (j : ℕ) (hj : j ≤ v.n) (x : Plane) :
    let path := g.oriented v s
    let e := d.initial v a s
    let S := symmetry a s
    S.Q.symm (d.axes g.angle 0 x) =
      rotP (cumulative (path.angle e) j)
        (S.Q.symm (d.axes g.angle (S.σ (v.position j)) x)) := by
  intro path e S
  induction j with
  | zero => simp only [cumulative,range_zero,sum_empty,Route.position,LatticeSymmetry.zero,turn_zero]
  | succ j ih =>
    let k := indexDir a s (v.spoke j)
    let r := S.σ (v.position j)
    have prev := Nat.le_of_succ_le hj
    have now : ‖pt r‖ ≤ 3/5*u := inside v a s len _ prev
    have next : S.σ (v.position (j+1)) = r + eu k := v.next a s j
    have near : ‖pt (r+eu k)‖ ≤ 3/5*u := next ▸ inside v a s len _ hj
    have step : path.angle e j = signed s (f.rotation g.angle (d.directed r k)) := by
      rw [PathData.angle,show path.perm j e = _ from d.follow v a s g len j prev]
      change signed s (g.twist (d.directed r k)) = _
      rw [tw]
    rw [ih prev,cumulative,cumulative,sum_range_succ,turn_comp,next,step]
    congr 1
    apply S.Q.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have q (t) (v : Plane) := symmetry_rot a s t v
    change d.axes g.angle r x = (symmetry a s).Q _
    rw [q]
    exact (d.axes_next g.angle g.labels now k near x).trans
      (congrArg _ (S.Q.apply_symm_apply _).symm)

theorem actual_offset (hl : 0 < l) (hu : 0 < u)
    (tw : g.twist = f.rotation g.angle) (len : (v.n:ℝ) ≤ 3/5*u) :
    let path := g.oriented v s
    let S := symmetry a s
    let V := S.σ (v.position v.n)
    l • S.Q (path.offset (d.initial v a s)) =
      c.reference (d.axes g.angle 0) V - triPoint l V := by
  intro path S V
  let r := fun k => S.σ (v.position k)
  let e := d.initial v a s
  let A := d.axes g.angle 0
  have each (j) (hj : j ∈ range v.n) :
      l • S.Q (rotP (cumulative (path.angle e) j) (path.d j + path.u e j)) =
        A (c.atIndex (r (j+1))) - A (c.atIndex (r j)) := by
    have q := (mem_range.mp hj).le
    let x := l⁻¹ • (c.atIndex (r (j+1)) - c.atIndex (r j))
    have u : path.d j + path.u e j = S.Q.symm (d.axes g.angle (r j) x) := by
      apply S.Q.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact d.along_step g v a s len j q
    have t : S.Q.symm (A x) = rotP (cumulative (path.angle e) j)
        (S.Q.symm (d.axes g.angle (r j) x)) := d.transported g v a s tw len j q x
    rw [u,← t,LinearIsometryEquiv.apply_symm_apply]
    unfold x
    rw [map_smul,smul_inv_smul₀ hl.ne',map_sub]
  change l • S.Q (∑ j ∈ range v.n,
    (rotP (cumulative (path.angle e) j) (path.d j+path.u e j)-path.d j)) = _
  rw [sum_sub_distrib,map_sub,smul_sub,map_sum,smul_sum,sum_congr rfl each,
    sum_range_sub (fun j => A (c.atIndex (r j)))]
  have dir : ∑ j ∈ range v.n, path.d j = pt (v.position v.n) := v.sum_steps _
  have zero : r 0 = 0 := by simp [r,Route.position,S.zero]
  rw [dir,← S.comm,zero,chart_origin hl hu c,← map_sub,← pt_scale]
  rfl

end Orient.Vib.DiscFrame
