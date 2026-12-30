import Order.LossRegion
import Order.ForwardMean
import Order.ExitTuning
import Orient.Rec.Clean

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete Code Fibre

private lemma shell_sep {p : Period} {c y : Plane} (room : 2*‖c-y‖ ≤ p.L) :
    sepDist p c y = ‖c-y‖ := by
  refine le_antisymm (p.sep_le_norm _ _) ?_
  apply le_ciInf
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have h := norm_sub_norm_le (p.shift w) (-(c-y))
  rw [norm_neg,sub_neg_eq_add,add_comm (p.shift w)] at h
  linarith only [h,room,p.shift_lower hw]

private lemma shell_particle {r : Run} {j i : ℕ} {p : Period} {X : Cloud} {c : Plane}
    (hx : r.admissible j p X) (hb : 1 < r.a.B) (hij : i ≤ j)
    (dense : ¬vacant r j p X (i,c)) (size : (400:ℝ) ≤ r.a.R i) :
    let d := (r.a.R i:ℝ)*r.spacing j
    ∃ a ∈ X, 1.99*d ≤ sepDist p c a.1 ∧ sepDist p c a.1 ≤ 2.01*d := by
  intro d
  have hl := spacing_pos hx
  have big : 400*r.spacing j ≤ d := mul_le_mul_of_nonneg_right size hl.le
  have pos : 0 < d := by linarith only [hl,big]
  have mono : r.a.R i ≤ r.a.R j := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < r.a.B) hij)
  have room : 4*d ≤ p.L := by
    have grow : d ≤ r.a.R j*r.spacing j :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mono) hl.le
    rw [hx.1,Params.M,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [grow,pos]
  let y := c + (2*d) • Rigid.E
  have dist : ‖c-y‖ = 2*d := by
    rw [norm_sub_rev]
    simp only [y,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*d),
      Rigid.norm_E,mul_one]
  have sep : sepDist p c y = 2*d := by
    rw [shell_sep (by rw [dist]; linarith only [room]),dist]
  have hit : ∃ a ∈ X, sepDist p y a.1 < 4*r.spacing j := by
    by_contra! miss
    have scale : step r j i = d/1024 := rfl
    apply dense
    refine ⟨y,?_,?_,miss⟩ <;> dsimp only <;> linarith only [scale,sep,pos]
  obtain ⟨a,ha,near⟩ := hit
  refine ⟨a,ha,?_,?_⟩
  · have tri := p.sep_triangle c a.1 y
    rw [p.sep_symm a.1 y] at tri
    linarith only [tri,sep,near,big]
  linarith only [p.sep_triangle c y a.1,sep,near,big]

theorem shell_leaf {r : Run} {j i : ℕ} {p : Period} {X : Cloud} {c : Plane}
    {N : ℕ → Finset Plane}
    (R : Ready r j) (hr : LargeR r.a) (hx : r.admissible j p X)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (mem : (i,c) ∈ allRings r j p X N)
    (dense : ¬vacant r j p X (i,c))
    (size : 1000*Code.threshold r.a ≤ (r.a.R i:ℝ)) :
    ∃ Q ∈ vertices r j p X, ∃ w : Lattice,
      let u := side (r.a.M j) Q
      let d := (r.a.R i:ℝ)*r.spacing j
      (r.a.R i:ℝ) ≤ 100*u ∧ 10*u ≤ (r.a.R i:ℝ) ∧
      1.8*d ≤ ‖ctr p Q + p.shift w-c‖ ∧ ‖ctr p Q + p.shift w-c‖ ≤ 2.2*d := by
  have hb : 1 < r.a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd : 0 < r.a.deepFactor := by linarith only [R.int.1]
  have hl := spacing_pos hx
  have hij : i < j := (in_rings.mp mem).1
  have hc : c ∈ clean r j p X N i := (in_rings.mp mem).2
  let d := (r.a.R i:ℝ)*r.spacing j
  have pos : 0 < d := mul_pos (by linarith only [size,R.threshold]) hl
  obtain ⟨a,ha,lo,hi⟩ := shell_particle hx hb hij.le dense (by linarith only [size,R.threshold])
  have dom := (hx.2.2.2.1 a ha).1
  obtain ⟨l,q⟩ := covering_leaf hd dom (r.a.M j) (fixed r j p X)
  let Q := addr p a.1 l
  let W := Fibre.width p Q
  have gauge : Code.gauge p (a.1-ctr p Q) ≤ W/2 := inside_addr dom l
  have near : sepDist p a.1 (ctr p Q) ≤ W :=
    (p.sep_le_norm _ _).trans ((norm_gauge p _).trans (by linarith only [gauge]))
  have lower : 1.99*d ≤ sepDist p c (ctr p Q) + W := by
    have tri := p.sep_triangle c (ctr p Q) a.1
    rw [p.sep_symm (ctr p Q) a.1] at tri
    exact lo.trans (tri.trans (add_le_add le_rfl near))
  have upper : sepDist p c (ctr p Q) ≤ 2.01*d + W :=
    (p.sep_triangle c a.1 (ctr p Q)).trans (add_le_add hi near)
  -- A smaller leaf would place its nearby fixed point inside the clean band.
  have large : d ≤ 100*W := by
    by_contra! small
    obtain ⟨y,hy,pin⟩ := leaf_pin hx (Q := Q) q
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (fixed_subset hy)
    have tri := p.sep_triangle c z.1 (ctr p Q)
    rw [p.sep_symm z.1 (ctr p Q)] at tri
    have scale : step r j i = d/1024 := rfl
    exact (clean_band hx hb hr net hij.le hc z hz
      (by linarith only [tri,lower,pin,small,pos,scale])
      (by linarith only [p.sep_triangle c (ctr p Q) z.1,upper,pin,small,pos,scale])).1 hy
  have sideLo : (r.a.R i:ℝ) ≤ 100*side (r.a.M j) Q := by
    apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc,side_eq hx.1 Q]
    exact large
  have reg : Code.Regular r j p X Q := ⟨q,by linarith only [size,sideLo,R.threshold]⟩
  have vertex : Q ∈ vertices r j p X := by
    have live := (lift_spec hx (mem_image_of_mem Prod.fst ha) (ctr p Q)).2
    have h := nearest p a.1 (ctr p Q) 0
    rw [p.shift_zero,add_zero] at h
    refine mem_filter.mpr ⟨q,reg.2,_,live,(h.trans gauge).trans ?_⟩
    rw [mul_div_assoc]
    change W/2 ≤ 3*W
    linarith only [width_pos p Q]
  have far : 24*W ≤ sepDist p c (ctr p Q) := Fibre.outside hx reg (centre_fixed hx net mem)
  have small : 10*W ≤ d := by linarith only [far,upper,pos]
  have cap : sepDist p (ctr p Q) c < 2.2*d := by
    rw [p.sep_symm]
    linarith only [upper,small,pos]
  obtain ⟨w,hw⟩ := p.sep_approx cap
  refine ⟨Q,vertex,w,sideLo,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc,side_eq hx.1 Q]
    exact small
  · rw [add_sub_right_comm]
    refine le_trans ?_ (p.sep_le (ctr p Q) c w)
    rw [p.sep_symm]
    linarith only [lower,small,pos]
  rw [add_sub_right_comm]
  exact hw.le

end Orient.Rec
