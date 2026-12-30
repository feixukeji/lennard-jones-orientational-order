import Order.DenseLeaf
import Order.IndexBall
import Order.SmallAlphabet

/-! Which indices appear is determined by the rounded prediction. The
disk used for the inverse image is strictly larger than the candidate
window, leaving room for all faces of the fine average. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q : Cell}
  {i : Lattice} {x : Plane}

def predictedOffset (a : Params) (u : ℝ) (d : Lattice × ℤ) (i : Lattice) :=
  (rotP (d.2*prec a)).symm (triPoint 1 i - predict a u d 0)

lemma vertex_reg (m : Q ∈ vertices r j p X) : Code.Regular r j p X Q :=
  ⟨(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2.1⟩

lemma image_close (pr : Predictions r j p X) (m : Q ∈ vertices r j p X)
    (h : x ∈ localSet p Q (support p X)) :
    ‖predictedOffset r.a (side (r.a.M j) Q) (prediction r j p Q X)
      (Code.atlas r j p Q X x) - (r.spacing j)⁻¹ • (x - ctr p Q)‖ ≤
        10 * prec r.a * side (r.a.M j) Q := by
  let d := prediction r j p Q X
  let A := rotP (d.2 * prec r.a)
  have pred := (prediction_ok pr (vertex_reg m) ⟨_,h⟩).2.2.1 _ h
  unfold predictedOffset
  rw [← A.norm_map,map_sub]
  change ‖A (A.symm _) - A _‖ ≤ _
  rw [LinearIsometryEquiv.apply_symm_apply]
  simpa only [predict,map_zero,add_zero,sub_add_eq_sub_sub,d,A] using pred

theorem image_disc (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (m : Q ∈ vertices r j p X)
    (near : ‖predictedOffset r.a (side (r.a.M j) Q) (prediction r j p Q X) i‖ ≤
      1.5 * side (r.a.M j) Q) :
    ∃ x ∈ localSet p Q (support p X), Code.atlas r j p Q X x = i := by
  let u := side (r.a.M j) Q
  let l := r.spacing j
  have hl : 0 < l := spacing_pos hx
  let d := prediction r j p Q X
  let v := predictedOffset r.a u d i
  let y := l • v + ctr p Q
  have h : 10000 ≤ u := R.threshold.trans (vertex_reg m).2
  have w : u*l = width p Q := side_eq hx.1 Q
  have n : ‖v‖ ≤ 1.5*u := near
  have close : ‖y-ctr p Q‖ ≤ 1.5 * width p Q := by
    rw [show y-ctr p Q = l • v by simp [y],norm_smul,Real.norm_of_nonneg hl.le,← w]
    linarith [mul_le_mul_of_nonneg_left n hl.le]
  obtain ⟨x,mx,dx⟩ := dense_leaf R hx m (y := y) (by linarith [width_pos p Q])
  have center : ‖x-ctr p Q‖ ≤ 2*width p Q := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
    change ‖x-y‖ ≤ l at dx
    linarith only [close,dx,w,hl,mul_le_mul_of_nonneg_right h hl.le]
  apply index_ball R hx pr (vertex_reg m) mx center
  have pos : ‖v-l⁻¹ • (x-ctr p Q)‖ ≤ 1 := by
    have a : v-l⁻¹ • (x-ctr p Q) = l⁻¹ • (y-x) := by
      rw [show y-x = l • v - (x-ctr p Q) by unfold y; abel,
        smul_sub _ (l • v),inv_smul_smul₀ hl.ne']
    rw [a,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,inv_mul_le_iff₀ hl,
      mul_one,norm_sub_rev]
    exact dx
  let k := Code.atlas r j p Q X x
  have eq : ‖v - predictedOffset r.a u d k‖ = ‖triPoint 1 i - triPoint 1 k‖ := by
    simp only [v,predictedOffset,← map_sub,sub_sub_sub_cancel_right,LinearIsometryEquiv.norm_map]
  rw [← eq]
  have z : ‖predictedOffset r.a u d k - l⁻¹ • (x-ctr p Q)‖ ≤ 10*prec r.a*u :=
    image_close pr m mx
  rw [norm_sub_rev] at z
  refine (norm_sub_le_norm_sub_add_norm_sub _ (l⁻¹ • (x-ctr p Q)) _).trans ?_
  change _ ≤ u/32
  linarith only [pos,z,h,mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ u)]

lemma index_lift (hx : r.admissible j p X) (reg : Code.Regular r j p X Q)
    (mx : x ∈ localSet p Q (support p X)) :
    x ∈ (X.image Prod.fst).image (liftAt p (ctr p Q)) := by
  obtain ⟨a,ha,e⟩ := support_wrap mx.1
  have w := width_small hx reg
  have v := mx.2
  rw [mul_div_assoc] at v
  unfold width at w
  exact Finset.mem_image.mpr ⟨p.wrap x,Finset.mem_image.mpr ⟨_,ha,e⟩,
    by rw [lift_wrap,liftAt_eq (by linarith [p.pos] : gauge p (x-ctr p Q) < p.L/2)]⟩

lemma predicted_iff (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (m : Q ∈ vertices r j p X) :
    i ∈ (candidates r j p X Q).image Prod.fst ↔
      gauge p (predictedOffset r.a (side (r.a.M j) Q) (prediction r j p Q X) i) ≤
        0.5625*side (r.a.M j) Q := by
  have reg := vertex_reg m
  unfold candidates
  dsimp only
  rw [ite_eq_right reg.2.not_gt]
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp mx).2.2
  intro h
  obtain ⟨x,mx,ex⟩ := image_disc R hx pr hs m (i := i)
    ((norm_gauge p _).trans (by linarith only [h,reg.2,R.threshold]))
  subst i
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨index_lift hx reg mx,mx,h⟩),rfl⟩

lemma occupied_eq (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) : occupied r j p X = vertices r j p X := by
  ext Q
  constructor
  · intro m
    obtain ⟨q,t,⟨v,x⟩,h⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨q,t,_,(candidate_index ⟨q,t⟩ h).1⟩
  intro m
  have reg := vertex_reg m
  obtain ⟨x,mx,hx'⟩ := dense_leaf R hx m (y := ctr p Q) (by
    rw [sub_self,norm_zero]; linarith [width_pos p Q])
  have w := mul_le_mul_of_nonneg_right (R.threshold.trans reg.2) (spacing_pos hx).le
  rw [side_eq hx.1] at w
  have a := inside_candidate hx pr reg hs mx.1
    ((gauge_bound p _).trans (by unfold width; linarith [spacing_pos hx]))
  exact Finset.mem_filter.mpr ⟨reg.1,reg.2,_,a⟩

end Orient.Rec.Fibre
