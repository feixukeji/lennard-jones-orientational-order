import Orient.Rec.Fibre.Chain
import Orient.Rec.Agreement

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X Y : Cloud} {Q : Cell}
  {x y : Plane} {v : Lattice}

lemma lift_wrap (p : Period) (c x : Plane) : liftAt p c (p.wrap x) = liftAt p c x := by
  obtain ⟨i,hi⟩ := (p.wrap_spec x).2
  let t := p.wrap x
  have shift (t : Plane) : liftAt p c (t+p.shift i) = liftAt p c t := by
    have f (a : ℝ) (k : ℤ) :
        ⌊(a+k*p.L)/p.L+1/2⌋ = ⌊a/p.L+1/2⌋+k := by
      rw [add_div,mul_div_cancel_right₀ _ p.pos.ne',add_right_comm,Int.floor_add_intCast]
    let w := t-c
    let a : Lattice := (⌊p.u w/p.L+1/2⌋,⌊p.v w/p.L+1/2⌋)
    change t+p.shift i-p.shift (⌊p.u (t+p.shift i-c)/p.L+1/2⌋,⌊p.v (t+p.shift i-c)/p.L+1/2⌋)
      = t-p.shift a
    rw [show t+p.shift i-c = w+p.shift i by unfold w; abel,
      (p.uv_shift _ _).1,(p.uv_shift _ _).2,f,f]
    change t+p.shift i-p.shift (a+i) = t-p.shift a
    rw [p.shift_add]; abel
  exact (shift t).symm.trans (congrArg _ hi.symm)

lemma close_lifts (e : p.wrap x = p.wrap y) (h : ‖x-y‖ ≤ p.L/4) : x = y := by
  have a : gauge p (x-y) < p.L/2 := (gauge_bound p _).trans_lt (by linarith [p.pos])
  have b : gauge p (y-y) < p.L/2 := (gauge_bound p _).trans_lt (by
    rw [sub_self,norm_zero]; linarith [p.pos])
  rw [← liftAt_eq a,← lift_wrap, e,lift_wrap,liftAt_eq b]

def Pair (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (X Y : Cloud) :=
  r.admissible j p X ∧ r.admissible j p Y ∧ AtlasOK r j p X ∧ AtlasOK r j p Y ∧
    Predictions r j p X ∧ Predictions r j p Y ∧
    fixed r j p X = fixed r j p Y ∧ signature r γ j p X = signature r γ j p Y

variable (H : Pair r γ j p X Y)

lemma entry_mem {a : ℕ} (ok : AtlasOK r j p X) (h : (a,x) ∈ entries r j p X) :
    p.wrap x ∈ X.image Prod.fst := by
  rw [← show _ = _ from ok.1]
  exact Finset.mem_image_of_mem _ h

set_option maxHeartbeats 800000 in
lemma entry_candidate {Q : Cell} {i : Lattice} :
    (Encodable.encode (Q,i),x) ∈ entries r j p X ↔
      Q ∈ leaves r.a (r.a.M j) p (fixed r j p X) ∧ (i,x) ∈ candidates r j p X Q := by
  constructor
  · intro h
    obtain ⟨T,ht,m⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨l,z⟩,hz,e⟩ := Finset.mem_image.mp m
    obtain ⟨a,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Encodable.encode_injective a)
    exact ⟨ht,hz⟩
  rintro ⟨hq,h⟩
  exact Finset.mem_biUnion.mpr ⟨Q,hq,Finset.mem_image.mpr ⟨(i,x),h,rfl⟩⟩

namespace Pair
include H

lemma left : r.admissible j p X := H.1
lemma right : r.admissible j p Y := H.2.1
lemma ox : AtlasOK r j p X := H.2.2.1
lemma oy : AtlasOK r j p Y := H.2.2.2.1
lemma px : Predictions r j p X := H.2.2.2.2.1
lemma py : Predictions r j p Y := H.2.2.2.2.2.1
lemma pins : fixed r j p X = fixed r j p Y := H.2.2.2.2.2.2.1
lemma sig : signature r γ j p X = signature r γ j p Y := H.2.2.2.2.2.2.2

lemma labels : labelSet r j p X = labelSet r j p Y :=
  congrArg (fun z => z.2.2.1) (Encodable.encode_injective H.sig)

set_option maxHeartbeats 800000 in
lemma match_entry {i : ℕ} (h : (i,x) ∈ entries r j p X) :
    ∃ y, (i,y) ∈ entries r j p Y ∧
      first p (entries r j p X) (p.wrap x) = first p (entries r j p Y) (p.wrap y) := by
  have t : (i,first p (entries r j p X) (p.wrap x)) ∈ labelSet r j p X :=
    Finset.mem_image.mpr ⟨(i,x),h,rfl⟩
  rw [H.labels] at t
  obtain ⟨⟨m,y⟩,hy,e⟩ := Finset.mem_image.mp t
  obtain ⟨rfl,eq⟩ := Prod.mk.inj e
  exact ⟨_,hy,eq.symm⟩

lemma regular_dist (reg : Code.Regular r j p X Q) (hx : (v,x) ∈ candidates r j p X Q)
    (hy : (v,y) ∈ candidates r j p Y Q) :
    ‖x-y‖ ≤ 20*prec r.a*side (r.a.M j) Q*r.spacing j := by
  obtain ⟨m,t⟩ := equal_leafData H.sig (Q := Q)
    (Finset.mem_filter.mpr ⟨reg.1,reg.2,(v,x),hx⟩)
  have pred : prediction r j p Q X = prediction r j p Q Y :=
    by have e := congrArg Prod.fst t; exact e
  have ry : Code.Regular r j p Y Q := ⟨(Finset.mem_filter.mp m).1,reg.2⟩
  unfold candidates at hx hy
  dsimp only at hx hy
  rw [ite_eq_right reg.2.not_gt] at hx hy
  obtain ⟨x',mx,ex⟩ := Finset.mem_image.mp hx
  obtain ⟨y',my,ey⟩ := Finset.mem_image.mp hy
  obtain ⟨eq,rfl⟩ := Prod.mk.inj ex
  obtain ⟨eq',rfl⟩ := Prod.mk.inj ey
  have a := (Finset.mem_filter.mp mx).2.1
  have b := (Finset.mem_filter.mp my).2.1
  have ax := (prediction_ok H.px reg ⟨_,a⟩).2.2.1 _ a
  have ay := (prediction_ok H.py ry ⟨_,b⟩).2.2.1 _ b
  rw [eq,pred,← dist_eq_norm] at ax
  rw [eq',← dist_eq_norm] at ay
  have g := (dist_triangle_left _ _ _).trans (add_le_add ax ay)
  have hl := spacing_pos H.left
  simp only [predict,dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,LinearIsometryEquiv.norm_map,
    ← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le] at g
  linarith [(inv_mul_le_iff₀ hl).mp g]

omit H in
lemma small_dist (s : side (r.a.M j) Q < threshold r.a) (hp : 0 < prec r.a)
    (hx : (v,x) ∈ candidates r j p X Q) (hy : (v,y) ∈ candidates r j p Y Q) :
    ‖x-y‖ ≤ 2*prec r.a := by
  unfold candidates at hx hy
  dsimp only at hx hy
  rw [ite_eq_left s] at hx hy
  obtain ⟨_,_,ex⟩ := Finset.mem_image.mp hx
  obtain ⟨_,_,ey⟩ := Finset.mem_image.mp hy
  obtain ⟨eq,rfl⟩ := Prod.mk.inj ex
  obtain ⟨eq',rfl⟩ := Prod.mk.inj ey
  have t := norm_sq_lt_of_cellIdx_eq hp (u := _-ctr p Q) (v := _-ctr p Q) (eq.trans eq'.symm)
  rw [sub_sub_sub_cancel_right] at t
  nlinarith

lemma entry_dist (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) (hl : 100*prec r.a ≤ p.L)
    {i : ℕ} (hx : (i,x) ∈ entries r j p X) (hy : (i,y) ∈ entries r j p Y) : ‖x-y‖ ≤ p.L/10 := by
  obtain ⟨Q,m,a⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨⟨v,z⟩,h,e⟩ := Finset.mem_image.mp a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have g := (entry_candidate.mp hy).2
  rcases lt_or_ge (side (r.a.M j) Q) (threshold r.a) with t|t
  · linarith [small_dist t hp h g]
  apply (H.regular_dist ⟨m,t⟩ h g).trans
  rw [mul_assoc,side_eq H.left.1]
  have b := div_le_self p.pos.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := Q.1))
  linarith [mul_le_mul_of_nonneg_right hs (div_nonneg p.pos.le (by positivity : 0 ≤ (2:ℝ)^Q.1)),p.pos]

end Pair
end Orient.Rec.Fibre
