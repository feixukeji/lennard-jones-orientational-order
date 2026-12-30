import Order.GridFit
import Order.TestMotion
import Order.LossRegion
import Order.RingStar

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete Code Fibre

private lemma grid_wrap_inj {p : Period} {S : Finset Lattice} {P Q : Patch}
    {c : Plane} {ε : ℝ} (he : ε ≤ 1/1000) (inj : Set.InjOn P ↑S)
    (locality : ∀ w ∈ S, ‖P w-c‖ ≤ p.L/10)
    (control : ∀ x ∈ S, ∀ y ∈ S, ‖(Q x-Q y)-(P x-P y)‖ ≤ ε*‖P x-P y‖) :
    Set.InjOn (p.wrap ∘ Q) ↑S := by
  intro x hx y hy eq
  have gap := control x hx y hy
  have near : ‖P x-P y‖ ≤ 2*p.L/10 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ c _).trans ?_
    rw [norm_sub_rev c]
    linarith only [locality x hx,locality y hy]
  have small : ‖Q x-Q y‖ ≤ 1.001*(2*p.L/10) := by
    have drift := gap.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    linarith only [near,(norm_sub_norm_le (Q x-Q y) (P x-P y)).trans drift]
  have close : Code.gauge p (Q x-Q y) < p.L/2 :=
    (gauge_bound p _).trans_lt (by linarith only [small,p.pos])
  have zero : Code.gauge p (Q y-Q y) < p.L/2 :=
    (gauge_bound p _).trans_lt (by rw [sub_self,norm_zero]; linarith only [p.pos])
  change p.wrap (Q x) = p.wrap (Q y) at eq
  have same : Q x = Q y := by
    rw [← liftAt_eq close,← lift_wrap,eq,lift_wrap,liftAt_eq zero]
  rw [same,sub_self,zero_sub,norm_neg] at gap
  apply inj hx hy
  by_contra ne
  exact gap.not_gt (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr ne) (by linarith only [he]))

theorem grid_measured {r : Run} {i j n : ℕ} {p : Period} {b : Record} {γ : ℝ} {B : Book}
    {X : Cloud} {P : Patch} {z : b.Space} {c : Plane} {v : Lattice}
    (R : Ready r j) (hx : r.admissible j p X)
    (src : Discrete r j B γ p X b) (rel : b.rel p r.a.ε b.lift z)
    (ha : r.a.analytic ≤ 1/1000) (pin : c ∈ b.K) (dom : c ∈ p.domain)
    (h : ∀ w ∈ gridBox v (n+1), P w ∈ support p X ∧
      16*step r j i ≤ sepDist p c (P w) ∧ sepDist p c (P w) ≤ 50000*step r j i ∧
      (∀ k, fan P w k ∈ support p X) ∧ Spokes (r.spacing j) (P w) (fan P w) 0.003)
    (inj : Set.InjOn P ↑(gridBox v (n+1)))
    (locality : ∀ w ∈ gridBox v (n+1), ‖P w-c‖ ≤ p.L/10) :
    gridMeasured (movingPatch p b P z) (r.spacing j) v n
      (bandError r j p (b.placed p z) (i,c)) := by
  let S := gridBox v (n+1)
  let Q := movingPatch p b P z
  let Y := b.placed p z
  obtain ⟨maps,control⟩ := moves src R.valid hx rel
  have mem (w) (hw : w ∈ S) : Q w ∈ support p Y := maps (h w hw).1
  have wrapped : Set.InjOn (p.wrap ∘ Q) ↑S :=
    grid_wrap_inj R.int.2.1 inj locality fun x hx y hy =>
      control _ (h x hx).1 _ (h y hy).1
  have star (w) (hw : w ∈ S) :
      ∃ e, Defect Q (r.spacing j) w e ∧ e^2 = errorAt r j p Y (p.wrap (Q w)) := by
    obtain ⟨m,_,_,f,sp⟩ := h w hw
    have t := R.frozen hx 0
    have freeze : Frozen (r.spacing j) (r.spacing j) (r.a.tol j) r.a.τ :=
      ⟨t.pos,t.tau,t.small,t.lo,t.hi,by rw [div_self t.pos.ne',sub_self,abs_zero]; linarith [t.tau]⟩
    refine defect_error t.pos ha ?_ (mem w hw) (fun k => maps (f k))
    exact drift_spokes (T := moved p b z) freeze R.int.2.1 sp fun k => control _ (f k) _ m
  have inside (w) (hw : w ∈ S) : p.wrap (Q w) ∈ band p (step r j i) c := by
    obtain ⟨m,lo,hi,_⟩ := h w hw
    obtain ⟨lower,upper⟩ := ring_pin_distance R hx src rel pin m
    have drift := mul_le_mul_of_nonneg_right R.int.2.1 (p.sep_nonneg c (P w))
    have dist : sepDist p c (p.wrap (Q w)) = sepDist p c (moved p b z (P w)) := by
      change _ = sepDist p c (Q w)
      rw [← p.sep_wrap c (Q w),p.wrap_eq dom]
    constructor <;> linarith only [dist,lower,upper,drift,lo,hi]
  choose! e de ee using star
  choose! a ma ea using fun w hw => support_wrap (mem w hw)
  have sub : S.image a ⊆ Y := image_subset_iff.mpr ma
  have ia : Set.InjOn a ↑S := fun x hx y hy eq =>
    wrapped hx hy ((ea x hx).symm.trans ((congrArg Prod.fst eq).trans (ea y hy)))
  refine ⟨e,de,?_⟩
  unfold bandError
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by
    split; exact error_nonneg ..; exact le_rfl)
  rw [sum_image ia]
  refine sum_le_sum fun w hw => ?_
  rw [ea w hw,ite_eq_left (inside w hw),ee w hw]

end Orient.Rec
