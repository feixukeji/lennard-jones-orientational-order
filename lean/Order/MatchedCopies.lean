import Order.GridScale
import Orient.Vib.Radial

/-! Compare two lists before any identifications have been decoded.
A small leaf or its neighbouring regular leaf gives sub-separation
accuracy. Two regular leaves use only their relative chart motion. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q B : Cell}
  {i k : Lattice} {x y x' y' : Plane}

def Paired (r : Run) (j : ℕ) (p : Period) (X Y : Cloud) :=
  r.admissible j p X ∧ r.admissible j p Y ∧ Predictions r j p X ∧ Predictions r j p Y ∧
    layout r j p X = layout r j p Y

namespace Paired
variable (h : Paired r j p X Y)
include h
lemma rev : Paired r j p Y X := ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.symm⟩
lemma leaves_eq : leaves r.a (r.a.M j) p (fixed r j p X) =
    leaves r.a (r.a.M j) p (fixed r j p Y) :=
  (Prod.mk.inj (Prod.mk.inj h.2.2.2.2).2).1
lemma vertices_eq : vertices r j p X = vertices r j p Y :=
  (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h.2.2.2.2).2).2).1
lemma pred_eq (Q : Cell) : prediction r j p Q X = prediction r j p Q Y :=
  congrFun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
    (Prod.mk.inj (Prod.mk.inj h.2.2.2.2).2).2).2).2).2 Q

lemma copy (R : Ready r j) (hs : prec r.a ≤ 1/1000)
    (q : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X)) (a : (i,x) ∈ candidates r j p X Q) :
    ∃ y, (i,y) ∈ candidates r j p Y Q := by
  have m : i ∈ (candidates r j p X Q).image Prod.fst := Finset.mem_image_of_mem _ a
  rw [table_eq R h.1 h.2.1 h.2.2.1 h.2.2.2.1 hs h.2.2.2.2 q] at m
  obtain ⟨⟨k,y⟩,b,e⟩ := Finset.mem_image.mp m
  subst i
  exact ⟨_,b⟩

lemma distance (q : Q ∈ vertices r j p X) (a : (i,x) ∈ candidates r j p X Q)
    (b : (i,y) ∈ candidates r j p Y Q) :
    ‖x-y‖ ≤ 20*prec r.a*width p Q := by
  have q' := h.vertices_eq ▸ q
  obtain ⟨mx,ex⟩ := candidate_index (vertex_reg q) a
  obtain ⟨my,ey⟩ := candidate_index (vertex_reg q') b
  have u := image_close h.2.2.1 q mx
  have v := image_close h.2.2.2.1 q' my
  rw [ex,h.pred_eq,norm_sub_rev] at u
  rw [ey] at v
  have e := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add u v)
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr (spacing_pos h.1)).le,inv_mul_le_iff₀ (spacing_pos h.1)] at e
  rw [width,← side_eq h.1.1]
  linarith

lemma short (R : Ready r j) (hp : 0 < prec r.a)
    (q : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X))
    (small : side (r.a.M j) Q ≤ 2*Code.threshold r.a)
    (a : (i,x) ∈ candidates r j p X Q) (b : (i,y) ∈ candidates r j p Y Q) :
    ‖x-y‖ ≤ r.a.η/4 := by
  have ht := R.threshold
  have pos : 0 < Code.threshold r.a := by linarith
  have e : prec r.a * (10000*Code.threshold r.a) = r.a.η*r.a.ε :=
    div_mul_cancel₀ _ (by positivity)
  have he := R.valid.2.2.1
  have t := mul_le_mul_of_nonneg_left R.int.2.1 he.le
  rcases lt_or_ge (side (r.a.M j) Q) (Code.threshold r.a) with u|u
  · refine (Pair.small_dist u hp a b).trans ?_
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  have m : Q ∈ vertices r j p X :=
    Finset.mem_filter.mpr ⟨q,u,_,(candidate_index ⟨q,u⟩ a).1⟩
  have le : r.spacing j ≤ 1 := R.spacing.trans (Vib.spacing_le_one (hn _) r.a.w.hm)
  have w : width p Q ≤ 2*Code.threshold r.a := by
    rw [width,← side_eq h.1.1]
    exact (mul_le_of_le_one_right (by unfold side; positivity) le).trans small
  exact (h.distance m a b).trans (by linarith [mul_le_mul_of_nonneg_left w hp.le])

lemma short_match (R : Ready r j) (hp : 0 < prec r.a)
    (q : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X))
    (b : B ∈ leaves r.a (r.a.M j) p (fixed r j p X))
    (sq : side (r.a.M j) Q ≤ 2*Code.threshold r.a)
    (sb : side (r.a.M j) B ≤ 2*Code.threshold r.a)
    (a : (i,x) ∈ candidates r j p X Q) (c : (k,y) ∈ candidates r j p X B)
    (a' : (i,x') ∈ candidates r j p Y Q) (c' : (k,y') ∈ candidates r j p Y B)
    (eq : p.wrap x = p.wrap y) : p.wrap x' = p.wrap y' := by
  have mem {C t v} (m : (v,t) ∈ candidates r j p Y C) : p.wrap t ∈ Y.image Prod.fst := by
    obtain ⟨z,mz,rfl⟩ := Finset.mem_image.mp (candidate_pos m)
    rwa [(lift_spec h.2.1 mz _).1]
  by_contra ne
  have far : r.a.η < sepDist p (p.wrap x') (p.wrap y') :=
    apart_image h.2.1.2.2.2.2 _ (mem a') _ (mem c') ne
  have t := far.trans_le (p.sep_triangle _ (p.wrap x) _)
  rw [p.sep_wrap x' x,eq,p.sep_wrap y y',p.sep_symm x' x] at t
  exact t.not_ge ((add_le_add ((p.sep_le_norm _ _).trans (h.short R hp q sq a a'))
    ((p.sep_le_norm _ _).trans (h.short R hp b sb c c'))).trans (by linarith [R.valid.2.2.1]))

end Paired

lemma candidate_tag (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X) (a : (i,x) ∈ candidates r j p X Q) :
    inner p Q (liftAt p (ctr p Q) x) ∧ liftLabel r j p X Q x = i ∧ x ∈ support p X := by
  have s : inner p Q x := (candidate_gauge hx pr hs q a).trans (by linarith [width_pos p Q])
  obtain ⟨m,h⟩ := candidate_index (vertex_reg q) a
  rw [liftLabel,innermost hx q s]
  exact ⟨s,h,m.1⟩

lemma wrap_transport (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (a : (i,x) ∈ candidates r j p X Q) (c : (k,y) ∈ candidates r j p X B)
    (eq : p.wrap x = p.wrap y) : act (move r j p X Q B) i = k := by
  obtain ⟨u,t,m⟩ := candidate_tag hx pr hs q a
  obtain ⟨v,w,_⟩ := candidate_tag hx pr hs b c
  have f : liftAt p (ctr p B) x = liftAt p (ctr p B) y := by rw [← lift_wrap,eq,lift_wrap]
  rw [← t,← w,transport_label R hx pr q b m u (by rw [f]; exact v)]
  exact congrArg (Code.atlas r j p B X) f

end Orient.Rec.Fibre
