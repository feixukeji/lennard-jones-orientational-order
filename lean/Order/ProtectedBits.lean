import Order.CollarRange
import Order.BitLog
import Order.SeamScale

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Swap
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel}
  {B A : Cloud} {F : Patch} {x : Plane × Bits}

lemma Source.near_retained (h : Source a j l p ν B F)
    (small : a.τ ≤ 1/1000) (hx : x ∈ ν.2.1)
    {y : Plane} (hy : y ∈ polygon a j p ν)
    (near : Close p x.1 (End.width a j/4) y)
    (bound : ‖liftAt p ν.1 y-ν.1‖ ≤ 2*K₀ a*a.R j) :
    x ∈ retained a j p ν := by
  let Y := liftAt p ν.1 y
  let X := liftAt p ν.1 x.1
  obtain ⟨dom,out⟩ := h.good.2.2.2.2.1 x hx
  have tiny : End.width a j/4 ≤ l j*a.R j/160 := by
    unfold End.width
    linarith only [mul_le_mul_of_nonneg_right h.size.gap (Nat.cast_nonneg (α := ℝ) (a.R j))]
  have dist : ‖Y-X‖ ≤ End.width a j/4 := by
    obtain ⟨d,hd⟩ := near
    obtain ⟨u,hu⟩ : ∃ u, Y = y-p.shift u := ⟨_,rfl⟩
    have t : ‖x.1+p.shift (-d-u)-Y‖ ≤ End.width a j/4 := by
      rw [norm_sub_rev,hu,shift_sub,shift_neg,show y-p.shift u-(x.1+(-p.shift d-p.shift u)) =
        y+p.shift d-x.1 by abel]
      exact hd
    have e : X = x.1+p.shift (-d-u) := by
      apply centered
      refine (norm_sub_le_norm_sub_add_norm_sub _ Y _).trans ?_
      change ‖Y-ν.1‖ ≤ _ at bound
      have le := mul_le_mul_of_nonneg_right h.size.upper (Nat.cast_nonneg (α := ℝ) (a.R j))
      linarith only [h.long,h.size.pos,le,t,bound,tiny,Nat.cast_nonneg (α := ℝ) (a.R j),
        mul_nonneg h.size.pos.le (Nat.cast_nonneg (α := ℝ) (a.R j))]
    rw [norm_sub_rev,e]
    exact t
  have big := h.size.big
  have r : 0 < 5*a.R j := by omega
  have inn : inside (5*a.R j) F Y :=
    inside_congr r (fun _ m => (h.fixed_boundary m).symm) hy.2
  have bad : ¬inside (5*a.R j) F X :=
    fun b => out ⟨dom,inside_congr r (fun _ m => h.fixed_boundary m) b⟩
  have exists_edge : ∃ w ∈ Concrete.boundary (5*a.R j),
      ‖F w-Y‖ ≤ ‖F (Concrete.next w)-F w‖+‖Y-X‖ := by
    by_contra! no
    exact bad (inside_move r inn no)
  obtain ⟨w,hw,close⟩ := exists_edge
  have b := boundary_iff.mp hw
  have mw : w ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  have edge : ‖F (Concrete.next w)-F w‖ ≤ 1.3*l j := by
    obtain ⟨i,e⟩ := next_spoke w
    rw [e]
    exact (star_radii h.size.pos (by linarith [h.size.τ.τ.1]) (by linarith) (h.old_star mw) i).2
  have d : ‖X-F w‖ ≤ l j*a.R j/40 := by
    rw [norm_sub_rev]
    have u := h.size.toBandSize.unit
    unfold smallDisp at u
    linarith only [norm_sub_le_norm_sub_add_norm_sub (F w) Y X,close,dist,tiny,edge,u,h.size.pos]
  obtain ⟨v,lo,hi,e⟩ := h.collar_label hw
    (in_support (Finset.mem_union_left B hx) dom ν.1) d
  have mv : v ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  obtain ⟨y,ym,ey,m,_⟩ := h.good.2.2.2.2.2.2.1 v (in_extended mv)
  have eq : y.1 = x.1 := by
    rw [← wrap_liftAt ν.1 (completion_dom h.good y ym),ey,e,wrap_liftAt _ dom]
  have same : y = x := by
    by_contra ne
    have le := (h.good.1 y ym x (Finset.mem_union_left _ hx) ne).trans_le (sep_norm ..)
    rw [eq,sub_self,norm_zero] at le
    exact h.η.not_ge le.le
  have lo' : 5*a.R j ≤ rad v := le_of_not_gt fun a =>
    Finset.disjoint_left.mp h.good.2.1 hx (same ▸ m.mpr a)
  have vb : v ∈ band a j := ⟨lo',by omega⟩
  obtain ⟨c,hc,ec⟩ := h.good.2.2.1.2.1 v vb
  refine Finset.mem_filter.mpr ⟨hx,v,vb,by omega,?_⟩
  have dc : ν.2.2 v ∈ p.domain := ec.symm ▸ (h.good.2.2.2.2.1 _ hc).1
  rw [← wrap_liftAt ν.1 dc,← h.good.2.2.2.2.2.1 v vb,e,wrap_liftAt _ dom]

def Protected (r : Run) (j : ℕ) (p : Period) :=
  ∀ ν B, 0 < r.old j p ν B → ∀ A, (∀ y ∈ A, y.1 ∈ r.polygon j p ν) →
    r.bits j p (ν.2.1 ∪ A) (ν.2.1 \ r.retained j p ν) =
      r.bits j p ν.2.1 (ν.2.1 \ r.retained j p ν)

theorem protected_uniform : Uniform D fun r _ =>
    ∀ j, r.Spaced j → ∀ p : Period, r.a.radius j ≤ p.L → Protected r j p := by
  intro w
  filter_upwards [fill_size w,local_scale w,End.seam_scale w] with a fs sc scale
  intro n v _ U _ j sp p hp ν B old A inside'
  let r := run a U
  obtain ⟨F,g,on'⟩ := old_view (a := a) (j := j) (l := r.spacing) (ν := ν)
    (p := p) (B := B) old
  have src : Source a j r.spacing p ν B F :=
    ⟨fs n v U j sp,(period_bounds n sc hp).2.2.2.1,v.2.2.1,g,on'⟩
  have rad := polygon_radius (l := r.spacing) (p := p) (ν := ν) src.rp
    (zero_lt_one.trans_le (K_large a)) ⟨B,old⟩
  apply Finset.prod_congr rfl
  intro x hx
  obtain ⟨xc,out⟩ := Finset.mem_sdiff.mp hx
  have ag : Agree p x.1 (End.width a j/4) (ν.2.1 ∪ A) ν.2.1 := by
    intro y near
    have no : y ∉ A := fun hy => out (src.near_retained scale.1 xc (inside' y hy) near
      (rad _ (inside' y hy)))
    simp [no]
  refine Finset.prod_congr rfl fun k hk => ?_
  have lim : k ≤ a.topBit j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have birth_le : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ lim
    exact Nat.zero_le _
  obtain ⟨pos,le⟩ := spacing_range v sp birth_le
  have size : 10*(2^k:ℕ)*r.spacing (birth a k) ≤ End.width a j/4 := by
    have b := (scale.2 j).2.1 _ lim
    push_cast at b ⊢
    linarith only [b,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^k)]
  refine End.bit_local pos src.size.τ.τ.1 scale.1 (S := support p (ν.2.1 ∪ A))
    (T := support p ν.2.1) (x := x.1) (y := x.1) ?_ x.2
  intro u hu
  exact ag.support_iff ⟨0,by rw [shift_zero,add_zero,add_sub_cancel_right]; exact hu.trans size⟩

end Orient.Swap
