import Orient.Rec.Fibre.Leaf
import Orient.Rec.Fibre.Track

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q : Cell} {x : Plane} {n : ℕ}

lemma choose_top (u : ℝ) (h : 1000 ≤ u) :
    ∃ n : ℕ, 1000*(2:ℝ)^n ≤ u ∧ u ≤ 2000*(2:ℝ)^n := by
  let t := ⌊u/1000⌋₊
  have ht : 1 ≤ t := Nat.le_floor (by push_cast; linarith)
  let n := Nat.log 2 t
  have a : (2:ℝ)^n ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : t ≠ 0)
  have b : t + 1 ≤ (2:ℕ)^(n+1) := Nat.lt_pow_succ_log_self (by decide) t
  have c : (t:ℝ)+1 ≤ (2:ℝ)^(n+1) := by exact_mod_cast b
  have d : (t:ℝ) ≤ u/1000 := Nat.floor_le (by linarith)
  have e : u/1000 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  rw [pow_succ] at c
  exact ⟨n,by linarith,by linarith⟩

lemma inside_candidate (hx : r.admissible j p X) (pr : Predictions r j p X)
    (reg : Code.Regular r j p X Q) (hs : prec r.a ≤ 1/1000)
    (hm : x ∈ support p X) (h : gauge p (x-ctr p Q) ≤ 0.53*width p Q) :
    (Code.atlas r j p Q X x,x) ∈ candidates r j p X Q := by
  let S := support p X
  let u := side (r.a.M j) Q
  let d := prediction r j p Q X
  let v := Code.atlas r j p Q X
  have hl := spacing_pos hx
  have w := width_pos p Q
  have t := width_small hx reg
  have m : x ∈ localSet p Q S := by
    refine ⟨hm,h.trans ?_⟩
    unfold width at *
    rw [mul_div_assoc]
    linarith
  obtain ⟨a,ha,e⟩ := support_wrap hm
  have z : x ∈ (X.image Prod.fst).image (liftAt p (ctr p Q)) := by
    exact Finset.mem_image.mpr ⟨p.wrap x,Finset.mem_image.mpr ⟨_,ha,e⟩,by
      rw [lift_wrap,liftAt_eq (h.trans_lt (by linarith))]⟩
  unfold candidates
  dsimp only
  rw [ite_eq_right reg.2.not_gt]
  refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨z,m,?_⟩,rfl⟩
  let R := rotP (d.2*prec r.a)
  let f := (r.spacing j)⁻¹ • (x-ctr p Q)
  let E := triPoint 1 (v x) - predict r.a u d f
  have b : ‖E‖ ≤ 10*prec r.a*u := (prediction_ok pr reg ⟨_,m⟩).2.2.1 x m
  have eq : triPoint 1 (v x) - predict r.a u d 0 = E + R f := by
    unfold E predict R
    rw [map_zero,add_zero]; abel
  change gauge p (R.symm (triPoint 1 (v x)-predict r.a u d 0)) ≤ 0.5625*u
  rw [eq,map_add,LinearIsometryEquiv.symm_apply_apply]
  refine (gauge_add _ _ _).trans (add_le_add (gauge_bound _ _) le_rfl |>.trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  have ga : gauge p f ≤ 0.53*u := by
    unfold f
    rw [gauge_smul p (inv_pos.mpr hl).le,inv_mul_le_iff₀ hl]
    have e : u*r.spacing j = width p Q := side_eq hx.1 Q
    linarith
  have hu : 0 ≤ u := by unfold u side; positivity
  linarith [mul_le_mul_of_nonneg_right hs hu]

lemma candidate_index (reg : Code.Regular r j p X Q) {i}
    (h : (i,x) ∈ candidates r j p X Q) :
    x ∈ localSet p Q (support p X) ∧ Code.atlas r j p Q X x = i := by
  unfold candidates at h
  dsimp only at h
  rw [ite_eq_right reg.2.not_gt] at h
  obtain ⟨_,m,e⟩ := Finset.mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨(Finset.mem_filter.mp m).2.1,rfl⟩

lemma cover_edge (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (reg : Code.Regular r j p X Q) (cap : 1000*(2:ℝ)^n ≤ side (r.a.M j) Q)
    (hm : x ∈ support p X) (g : gauge p (x-ctr p Q) ≤ width p Q/2)
    {y} (my : y ∈ support p X) (e : near (r.spacing j) x y) :
    ∃ P a, Indexed r j p X Q P n a ∧ P 0 = x ∧ P (1,0) = y ∧
      ∀ i ∈ ball (4*2^n+1), gauge p (P i-ctr p Q) ≤ 0.53*width p Q := by
  have hl := spacing_pos hx
  have w := width_pos p Q
  have t : ‖x-ctr p Q‖ ≤ 2*width p Q := (norm_gauge _ _).trans (by linarith)
  have m := local_mem hx hm t
  have sl := leaf_slice R hx pr reg m
  have f := R.frozen hx n
  have u := mul_le_mul_of_nonneg_right cap hl.le
  rw [side_eq hx.1 Q] at u
  have d := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) hl.le
  have my' := interior_mem hx cap t my (by push_cast; linarith [e.2])
  obtain ⟨a,ea⟩ := Rigid.hex_one.mp ((sl.edges _ m _ my').mp e)
  obtain ⟨_,P,hp,_,spec⟩ := sl.gate m (fun _ hy l => interior_mem hx cap t hy l) f
  have root : (P ∘ turn a false) 0 = x := by simpa using hp.1
  refine ⟨P ∘ turn a false,a,fun i hi => ?_,root,?_,fun i hi => ?_⟩
  · rw [root]; exact ⟨(spec _ ((turn_mem _ _).mpr hi)).1,(spec _ ((turn_mem _ _).mpr hi)).2.1⟩
  · change P (turn a false (eu 0)) = y
    rw [turn_eu,add_zero]
    have a' := spec (eu a) (by simpa only [zero_add] using step_mem (zero_mem (4*2^n)) a)
    exact sl.inj a'.1 my' (a'.2.1.trans (sub_eq_iff_eq_add'.mp ea).symm)
  have l := (spec _ ((turn_mem a false).mpr hi)).2.2
  rw [turn_hex] at l
  have h : (hex i:ℝ) ≤ 4*2^n+1 := by exact_mod_cast in_ball.mp hi
  simp only [Function.comp_apply]
  rw [← sub_add_sub_cancel _ x (ctr p Q)]
  refine (gauge_add _ _ _).trans ((add_le_add (gauge_bound _ _) g).trans ?_)
  unfold width
  linarith [mul_le_mul_of_nonneg_left h hl.le]

variable {γ : ℝ} {b : Record} {z : b.Space}

theorem Linked.regular_edge (L : Linked r γ j p X Y b z) (R : Ready r j)
    (reg : Code.Regular r j p X Q) (hs : prec r.a ≤ 1/1000)
    (hm : x ∈ support p X) (g : gauge p (x-ctr p Q) ≤ width p Q/2)
    {y} (my : y ∈ support p X) (e : near (r.spacing j) x y) :
    ‖displacement p b z x-displacement p b z y‖ ≤
      10*r.a.b+80000*prec r.a*r.spacing j := by
  have h := L.pair
  have lower : 1000 ≤ side (r.a.M j) Q := by
    apply le_trans _ reg.2
    unfold Code.threshold
    linarith [R.int.1]
  obtain ⟨n,cap,hi⟩ := choose_top _ lower
  obtain ⟨P,a,idx,root,t,d⟩ := cover_edge R h.left h.px reg cap hm g my e
  let F := moved p b z ∘ P
  let I := Code.atlas r j p Q X
  have ry : Code.Regular r j p Y Q := ⟨by rw [← h.pins]; exact reg.1,reg.2⟩
  have m (i) (u : i ∈ ball (4*2^n+1)) : (I (P i),P i) ∈ candidates r j p X Q :=
    inside_candidate h.left h.px reg hs (idx _ u).1.1 (d _ u)
  have c (i) (u : i ∈ ball (4*2^n+1)) : (I (P i),F i) ∈ candidates r j p Y Q :=
    L.candidate reg.1 (m _ u)
  have l (i) (u : i ∈ ball (4*2^n+1)) :
      ‖P i-F i‖ ≤ 20*prec r.a*side (r.a.M j) Q*r.spacing j :=
    h.regular_dist reg (m _ u) (c _ u)
  have jdx : Indexed r j p Y Q F n a := by
    intro i u
    obtain ⟨w,eq⟩ := candidate_index ry (c _ u)
    exact ⟨w,by rw [eq,(candidate_index ry (c 0 (zero_mem _))).2]; exact (idx _ u).2⟩
  have dx (i) (u : i ∈ ball (4*2^n+1)) : ‖P i-ctr p Q‖ ≤ 1.06*width p Q :=
    (norm_gauge p _).trans (by linarith [d i u])
  have w := width_pos p Q
  have tx := leaf_accurate R h.left h.px reg cap a idx (fun i u => (dx i u).trans (by linarith))
  have ty := leaf_accurate R h.right h.py ry cap a jdx (by
    intro i u
    have a := l i u
    rw [norm_sub_rev,mul_assoc,side_eq h.left.1] at a
    apply (norm_sub_le_norm_sub_add_norm_sub _ (P i) _).trans
    unfold width at *
    linarith [dx i u,mul_le_mul_of_nonneg_right hs w.le])
  have q := edge_diff tx ty R.valid.2.2.2.2.2.2.2.1.le (fun i u => l i
    (in_ball.mpr (by have := in_ball.mp u; omega)))
  have eq : displacement p b z x-displacement p b z y = (P (1,0)-P 0)-(F (1,0)-F 0) := by
    simp only [F,Function.comp_apply,t,root,displacement]; abel
  rw [eq]
  apply q.trans
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  have hp := R.valid.2.2.1
  have he := R.valid.2.2.2.2.2.2.2.2.1
  have ht : 0 < Code.threshold r.a := by unfold Code.threshold; linarith [R.int.1]
  have pp : 0 < prec r.a := by unfold prec; positivity
  linarith [mul_le_mul_of_nonneg_left hi (mul_pos pp (spacing_pos h.left)).le]

end Orient.Rec.Fibre
