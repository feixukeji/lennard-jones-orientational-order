import Orient.Swap.Str.Core
import Orient.Swap.Str.Interior
import Orient.Swap.Str.Trigger

/-! §6.4. The core trigger survives both exchanges. Only sewing and the
periodic domain condition are used on the output; no positivity test or
membership in the periodic seam is assumed. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {a : Params} {j : ℕ} {l b : ℝ} {p q : Period} {ν : Channel}
  {A D X : Cloud} {u w : Patch} {x y z : Plane}

lemma good_local {S T : Set Plane} (h : Good l b S x)
    (eq : ∀ y, ‖y-x‖ ≤ 13/10*l → (y ∈ S ↔ y ∈ T)) (hy : x ∈ T) :
    Good l b T x := by
  obtain ⟨_,v,inj,mem,all,f⟩ := h
  exact ⟨hy,v,inj,fun i => ⟨(eq _ (mem i).2.2).mp (mem i).1,(mem i).2⟩,
    fun _ h n => all _ ((eq _ n.2).mpr h) n,f⟩

lemma shift_support (v : Lattice) (h : x ∈ support p X) : x+p.shift v ∈ support p X := by
  obtain ⟨b,hb,hd,k,rfl⟩ := support_iff.mp h
  exact support_iff.mpr ⟨b,hb,hd,k+v,by rw [shift_add,add_assoc]⟩

lemma shift_good (v : Lattice) (h : Good l b (support p X) x) :
    Good l b (support p X) (x+p.shift v) := by
  obtain ⟨hx,f,inj,mem,all,h⟩ := h
  refine ⟨shift_support v hx,fun i => f i+p.shift v,
    fun _ _ e => inj (add_right_cancel e),fun i => ⟨shift_support v (mem i).1,
      by simpa [near] using (mem i).2⟩,?_,fun i => by simpa using h i⟩
  intro y hy n
  have m := shift_support (-v) hy
  rw [shift_neg,← sub_eq_add_neg] at m
  obtain ⟨i,e⟩ := all _ m ⟨fun e => n.1 (sub_eq_iff_eq_add.mp e),by
    rw [show y-p.shift v-x = y-(x+p.shift v) by abel]; exact n.2⟩
  exact ⟨i,eq_sub_iff_add_eq.mp e⟩

lemma good_lift {r : Run} (ok : ¬ r.bad j q X) (h : x ∈ support q X) :
    Good (r.spacing j) (r.a.tol j) (support q X) x := by
  obtain ⟨b,hb,_,v,rfl⟩ := support_iff.mp h
  exact shift_good v (Classical.byContradiction fun n => ok ⟨b,hb,Or.inr n⟩)

lemma outer_control {s : ℕ → ℝ} (old : 0 < old a s j p ν A)
    (sc : Scale a j (s j)) (es : EdgeScale a (s j))
    (near : ‖x-centre (a.R j) p ν‖ ≤ radius (s j) (a.R j)) :
    inside (5*a.R j) (liftAt p ν.1 ∘ ν.2.2) x := by
  obtain ⟨Y,hy,reg⟩ := regular_witness old
  have r := sc.large
  have l := sc.spacing
  have hr : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr (by omega)
  refine central_inside (θ := angle (a.R j) p ν) (by omega) l fun v hv => ?_
  have e := boundary_iff.mp hv
  have m : v ∈ patch (a.R j) true := in_patch (by omega) (by omega)
  have z : cap (a.C₁*a.lam*(a.R j:ℝ)^(1/8:ℝ))
      ‖(Y-motion (a.R j) (s j) p ν) v‖ ≠ 0 := by
    simp only [regularity,ne_eq,mul_eq_zero,not_or] at reg
    exact Finset.prod_ne_zero_iff.mp reg.1.1.1 v (in_extended m)
  have d := (cap_support (mul_pos es.1 (by positivity)) z).trans
    (show 2*(a.C₁*a.lam*(a.R j:ℝ)^(1/8:ℝ)) ≤ a.C*(a.R j:ℝ)^(1/8:ℝ) by
      rw [← mul_assoc]; gcongr; exact es.2.1)
  have eq := hy.2.2.2.2.2.1 v ⟨e.ge,by omega⟩
  rw [Function.comp_apply,← eq]
  have g := d.trans sc.close
  rw [Pi.sub_apply,motion] at g
  unfold radius at near
  push_cast
  rw [show Y v-x-rotP (angle (a.R j) p ν) (triPoint (s j) v) =
    Y v-(centre (a.R j) p ν+rotP (angle (a.R j) p ν) (triPoint (s j) v))+
      (centre (a.R j) p ν-x) by abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev _ x]
  linarith [mul_pos l hr]

lemma old_core {s : ℕ → ℝ} (old : 0 < old a s j p ν A)
    (sc : Scale a j (s j)) (es : EdgeScale a (s j)) (large : 100*(s j*a.R j) ≤ p.L)
    (sew : sewing a j (s j) p ν true false A u D)
    (near : ‖x-centre (a.R j) p ν‖ ≤ radius (s j) (a.R j))
    {b : Plane × Bits} (hb : b ∈ ν.2.1 ∪ A) {v : Lattice} (e : x = b.1+p.shift v) :
    (x,b.2) ∈ D := by
  rcases Finset.mem_union.mp hb with ext|mem
  · obtain ⟨_,good,_⟩ := regular_witness old
    obtain ⟨dom,far⟩ := good.2.2.2.2.1 _ ext
    have hr := sc.large
    have hz := (trigger_exists old (mul_pos sc.centre.1 (Nat.cast_pos.mpr (by omega)))).1
    have bnd := mul_le_mul_of_nonneg_right sc.centre.2 (Nat.cast_nonneg (α := ℝ) (a.R j))
    have h := norm_sub_le_norm_sub_add_norm_sub x (centre (a.R j) p ν) ν.1
    rw [norm_sub_rev (centre (a.R j) p ν) ν.1] at h
    have ce : liftAt p ν.1 b.1 = x := by
      refine (centered v ?_).trans e.symm
      rw [← e]
      unfold radius at near
      linarith [mul_nonneg sc.spacing.le (Nat.cast_nonneg (α := ℝ) (a.R j))]
    exact (far ⟨dom,ce.symm ▸ outer_control old sc es near⟩).elim
  exact central_core sc sew rfl large near mem e

variable {U : Correction}

theorem periodic_bad
    (old : 0 < (run a U).old j p ν A)
    (sc : Scale a j ((run a U).spacing j)) (es : EdgeScale a ((run a U).spacing j))
    (large : 100*((run a U).spacing j*a.R j) ≤ p.L)
    (ref : (run a U).reference j q) (ang : q.angle = (run a U).fitAngle j p ν)
    (op : sewing a j ((run a U).spacing j) p ν true false A u D)
    (ot : sewing a j ((run a U).spacing j) p ν true true X w D)
    (dom : ∀ b ∈ X, b.1 ∈ q.domain) : (run a U).bad j q X := by
  let r := run a U
  let l := r.spacing j
  let z := centre (a.R j) p ν
  let Y := ν.2.1 ∪ A
  have pos : 0 < l := sc.spacing
  have hr : (64:ℝ) ≤ a.R j := by exact_mod_cast sc.large
  have eq : torus a j l p ν = q := torus_eq (r := r) ref ang
  have L : 100*(l*a.R j) ≤ q.L := by
    change q.L = ((100*a.R j:ℕ):ℝ)*l at ref
    rw [ref]; push_cast; exact le_of_eq (by ring)
  have h : 0 < Concrete.old a r.spacing j p ν A := old
  obtain ⟨b,hb,hx,off⟩ := (trigger_exists h
    (mul_pos sc.centre.1 (by linarith))).2
  let x := liftAt p ν.1 b.1
  have inner : ‖x-z‖ ≤ l*a.R j/16 := hx.trans (by
    linarith [mul_le_mul_of_nonneg_right sc.centre.2 (Nat.cast_nonneg (α := ℝ) (a.R j))])
  have rad (y : Plane) (d : ‖y-x‖ ≤ 3*l) : ‖y-z‖ ≤ radius l (a.R j) := by
    unfold radius
    linarith [norm_sub_le_norm_sub_add_norm_sub y x z,mul_le_mul_of_nonneg_left hr pos.le]
  have xc : (x,b.2) ∈ D := by
    obtain ⟨k,hk⟩ : ∃ k, x = b.1-p.shift k := ⟨_,rfl⟩
    exact old_core h sc es large op (rad x (by simp; positivity)) hb
      (v := -k) (by rw [hk,shift_neg,sub_eq_add_neg])
  by_contra ok
  have bit : b.2 = ∅ := by
    by_contra ne
    exact ok ⟨_,core_mem ot eq xc,Or.inl ne⟩
  obtain ⟨_,good,_⟩ := regular_witness h
  have ad : ∀ b ∈ A, b.1 ∈ p.domain := fun _ m => (good.2.2.2.1 _ m).1
  have sy : x ∈ support p Y := in_support hb (by
    rcases Finset.mem_union.mp hb with m|m
    · exact (good.2.2.2.2.1 _ m).1
    exact ad _ m) _
  have same (y) (d : ‖y-x‖ ≤ 3*l) : y ∈ support q X ↔ y ∈ support p Y := by
    constructor
    · intro hy
      obtain ⟨c,hc,_,v,e⟩ := support_iff.mp hy
      have m := central_core sc ot eq L (rad y d) hc e
      obtain ⟨f,hf,hd,k,hk⟩ := support_iff.mp (core_support op rfl ad m)
      exact support_iff.mpr ⟨f,Finset.mem_union_right _ hf,hd,k,hk⟩
    intro hy
    obtain ⟨c,hc,_,v,e⟩ := support_iff.mp hy
    exact core_support ot eq dom (old_core h sc es large op (rad y d) hc e)
  have loc (y) (hy : y ∈ support p Y) (d : ‖y-x‖ ≤ 13/10*l) :
      Good l (a.tol j) (support p Y) y := by
    refine good_local (good_lift ok ((same y (by linarith)).mpr hy)) (fun v hv => same v ?_) hy
    linarith [norm_sub_le_norm_sub_add_norm_sub v y x]
  apply off
  have be : b = (b.1,∅) := Prod.ext rfl bit
  conv_lhs => arg 5; rw [be]
  obtain ⟨k,hk⟩ : ∃ k, x = b.1-p.shift k := ⟨_,rfl⟩
  have lift (y) (hy : y ∈ support p Y) (d : ‖y-b.1‖ ≤ 13/10*l) :
      Good l (a.tol j) (support p Y) y := by
    have g := shift_support (-k) hy
    rw [shift_neg,← sub_eq_add_neg] at g
    have e := shift_good k (loc _ g (by rw [hk,sub_sub_sub_cancel_right]; exact d))
    rwa [sub_add_cancel] at e
  have atb : b.1 ∈ support p Y := by
    have m := shift_support k sy
    rwa [hk,sub_add_cancel] at m
  exact trigger_off pos sc.tau (lift b.1 atb (by simp; positivity)) fun y hy n => lift y hy n.2

end Orient.Swap.Str
