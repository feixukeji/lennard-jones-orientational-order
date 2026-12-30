import Orient.Rigid.Star
import Orient.Rec.Scale

/-! Stability of the current good stars. Neighbour stars exclude extra
points just beyond the cutoff, even when the centre is fixed. -/
noncomputable section
open LJ LJ.Local Set Metric
open scoped Classical
namespace Orient.Rec
open Rigid

private lemma closest (w : Plane) (lo : 1.3 ≤ ‖w‖) (hi : ‖w‖ ≤ 1.32) :
    ∃ i, dist w (T (eu i)) ≤ 0.9 := by
  let t := 0.62 / ‖w‖
  have hp : 0 < ‖w‖ := by linarith
  have ht : 0 < t := by unfold t; positivity
  have e : t*‖w‖ = 0.62 := div_mul_cancel₀ _ hp.ne'
  let x := t • w
  have ex : ‖x‖ = 0.62 := by rw [norm_smul,Real.norm_of_nonneg ht.le,e]
  obtain ⟨i,h⟩ := annulus x ex.ge (by linarith)
  let v := T (eu i)
  have ne : ‖v‖ = 1 := unit_norm i
  have a : dist (x+x) v ≤ 0.8 := by
    have hh := pow_le_pow_left₀ dist_nonneg h 2
    change dist x v ^ 2 ≤ _ at hh
    rw [dist_eq_norm,norm_sub_sq_real,ne,ex] at hh
    apply le_of_sq_le_sq _ (by norm_num)
    rw [dist_eq_norm,norm_sub_sq_real,inner_add_left,← two_smul ℝ,norm_smul,ne,ex]
    norm_num
    linarith
  have b : dist w (x+x) ≤ 0.08 := by
    have t' : 0 ≤ 1-2*t := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (1-2*t)*‖w‖) hp
    rw [dist_eq_norm,← two_smul ℝ,show w - (2:ℝ) • x = (1-2*t) • w by
      rw [sub_smul,one_smul,mul_smul],norm_smul,Real.norm_of_nonneg t']
    linarith
  exact ⟨i,(dist_triangle _ (x+x) _).trans (by change _ + dist _ v ≤ _; linarith)⟩

lemma extra_gap {S : Set Plane} {x z : Plane} {q : ℝ}
    (hq : 0 < q) (hs : q ≤ 1/1000) (h : Good 1 q S x)
    (g : ∀ y ∈ S, near 1 x y → Good 1 q S y)
    (hz : z ∈ S) (hi : ‖z-x‖ ≤ 1.32) : ‖z-x‖ ≤ 1.3 := by
  by_contra! lo
  obtain ⟨a,f⟩ := some_fit hq.le (by linarith) h
  obtain ⟨i,t⟩ := closest (rotP a (z-x)) (by rw [LinearIsometryEquiv.norm_map]; exact lo.le)
    (by rw [LinearIsometryEquiv.norm_map]; exact hi)
  obtain ⟨y,hy,hn,he⟩ := f.from_unit i
  have ne : z ≠ y := by
    rintro rfl
    linarith [hn.2]
  have l := site_sep (by linarith) (g _ hy hn) hz ne
  have u := dist_triangle_right (rotP a (z-x)) (rotP a (y-x)) (T (eu i))
  rw [(rotP a).isometry.dist_eq,dist_sub_right] at u
  linarith

variable {α : Type} {f g : α → Plane} {ε q τ : ℝ}

def Relative (ε : ℝ) (f g : α → Plane) :=
  ∀ i j, ‖(g i-g j)-(f i-f j)‖ ≤ ε*‖f i-f j‖

namespace Relative
variable (h : Relative ε f g)
include h
lemma lengths (i j : α) : |‖g i-g j‖-‖f i-f j‖| ≤ ε*‖f i-f j‖ :=
  (abs_norm_sub_norm_le _ _).trans (h i j)

lemma eq_iff (hs : ε < 1) {i j} : g i = g j ↔ f i = f j := by
  have e := h.lengths i j
  constructor
  · intro t
    rw [t,sub_self,norm_zero,zero_sub,abs_neg,abs_of_nonneg (norm_nonneg _)] at e
    by_contra ne
    exact e.not_gt (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr ne) hs)
  intro t
  rw [t,sub_self,norm_zero,mul_zero,sub_zero,abs_of_nonneg (norm_nonneg _)] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

lemma err_unit (he : ε ≤ 1/1000) (hs : q ≤ 1/1000)
    (ht : q+5*ε ≤ τ) {i j} (a : err 1 (f i-f j) ≤ q) :
    err 1 (g i-g j) ≤ τ ∧ ‖g i-g j‖ ≤ 1.3 := by
  simp only [err,one_pow,div_one] at a ⊢
  have x := abs_le.mp (length_err (norm_nonneg _) a)
  have t := h.lengths i j
  have d : |‖g i-g j‖-‖f i-f j‖| ≤ 1.1*ε := by
    have p : 0 < ‖f i-f j‖ := by linarith [x.1]
    have ep := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans t) p
    nlinarith [x.2]
  have y : ‖g i-g j‖ ≤ 1.3 := by linarith [x.2,(abs_le.mp d).2]
  refine ⟨?_,y⟩
  have b : |‖g i-g j‖^2 - ‖f i-f j‖^2| ≤ 5*ε := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith [mul_le_mul_of_nonneg_left
      (by linarith [x.2] : ‖g i-g j‖ + ‖f i-f j‖ ≤ 3)
      (abs_nonneg (‖g i-g j‖-‖f i-f j‖)),abs_nonneg (‖g i-g j‖-‖f i-f j‖)]
  exact (abs_sub_le _ (‖f i-f j‖^2) _).trans (by linarith)

lemma turn_pos (he : ε ≤ 1/1000) (hs : q ≤ 1/1000) {i j k : α}
    (a : err 1 (f j-f i) ≤ q) (b : err 1 (f k-f i) ≤ q)
    (c : err 1 (f k-f j) ≤ q) (pos : 0 < Local.cross (f j-f i) (f k-f i)) :
    0 < Local.cross (g j-g i) (g k-g i) := by
  have a' := (h.err_unit he hs le_rfl a).2
  simp only [err,one_pow,div_one] at a b c
  let u := f j-f i
  let v := f k-f i
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  rw [norm_sub_rev] at c
  rw [show f j-f k = u-v by unfold u v; abel,norm_sub_sq_real] at c
  obtain ⟨c₁,c₂⟩ := abs_le.mp c
  have l : (0.99:ℝ) ≤ ‖u‖^2 := by unfold u; linarith
  have m : (0.99:ℝ) ≤ ‖v‖^2 := by unfold v; linarith
  have d : |inner ℝ u v| ≤ 0.6 := by
    rw [abs_le]
    unfold u v at *
    constructor <;> linarith
  have t := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs] at t
  have cp : 0.5 ≤ Local.cross u v := by
    change 0 < Local.cross u v at pos
    nlinarith [cross_sq u v,mul_le_mul l m (by norm_num) (sq_nonneg _)]
  have e (j) (hj : |‖f j-f i‖^2-1| ≤ q) : dist (f j-f i) (g j-g i) ≤ 0.002 := by
    rw [dist_comm,dist_eq_norm]
    apply (h j i).trans
    nlinarith [(abs_le.mp (length_err (norm_nonneg _) hj)).2,norm_nonneg (f j-f i)]
  have y := (abs_le.mp (length_err (norm_nonneg _) b)).2
  have w := cross_change u v (g j-g i) (g k-g i)
  unfold u v at w cp
  linarith [mul_le_mul (e j a) (show ‖f k-f i‖ ≤ 2 by linarith) (norm_nonneg _) (by norm_num),
    mul_le_mul a' (e k b) dist_nonneg (by norm_num)]

theorem unit_star (he : ε ≤ 1/1000) (hq : 0 < q) (hs : q ≤ 1/1000)
    (ht : q+5*ε ≤ τ) (i : α) (a : Good 1 q (range f) (f i))
    (m : ∀ y ∈ range f, near 1 (f i) y → Good 1 q (range f) y) :
    Good 1 τ (range g) (g i) := by
  obtain ⟨v,inj,mem,all,tests⟩ := a.2
  choose l hl using fun k => (mem k).1
  have eq : ∀ k, f (l k) = v k := hl
  have inj' {i j} : g i = g j ↔ f i = f j := h.eq_iff (by linarith)
  have ea (k) : err 1 (f (l k)-f i) ≤ q := by rw [eq]; exact (tests k).1
  have eb (k) : err 1 (f (l (k+1))-f (l k)) ≤ q := by rw [eq,eq]; exact (tests k).2.1
  refine ⟨mem_range_self _,g ∘ l,?_,?_,?_,?_⟩
  · intro k u e
    exact inj ((eq k).symm.trans ((inj'.mp e).trans (eq u)))
  · intro k
    exact ⟨mem_range_self _,fun e => (mem k).2.1 ((eq k).symm.trans (inj'.mp e)),
      by simpa [show (1.3:ℝ) = 13/10 by norm_num] using (h.err_unit he hs ht (ea k)).2⟩
  · rintro _ ⟨j,rfl⟩ hn
    have y := (abs_le.mp (h.lengths j i)).1
    have z : ‖f j-f i‖ ≤ 1.32 := by nlinarith [hn.2,norm_nonneg (f j-f i)]
    have u := extra_gap hq hs a m (mem_range_self j) z
    obtain ⟨k,hk⟩ := all _ (mem_range_self j) ⟨fun e => hn.1 (inj'.mpr e),by linarith⟩
    exact ⟨k,inj'.mpr ((eq k).trans hk)⟩
  intro k
  exact ⟨(h.err_unit he hs ht (ea k)).1,(h.err_unit he hs ht (eb k)).1,
    h.turn_pos he hs (ea k) (ea (k+1)) (eb k) (by rw [eq,eq]; exact (tests k).2.2)⟩

open Concrete.Code

omit h in
lemma unscale_good {ℓ : ℝ} (hl : 0 < ℓ) {S : Set Plane} {x : Plane}
    (a : Good 1 q ((ℓ⁻¹ • ·) '' S) (ℓ⁻¹ • x)) : Good ℓ q S x := by
  obtain ⟨⟨y,hy,e⟩,v,inj,mem,all,ht⟩ := a
  have he {a b : Plane} : ℓ⁻¹ • a = ℓ⁻¹ • b ↔ a = b := smul_right_inj (inv_ne_zero hl.ne')
  have ex : y = x := he.mp e
  choose w hw eq using fun i => (mem i).1
  have t (i) : ℓ⁻¹ • w i = v i := eq i
  refine ⟨ex ▸ hy,w,fun i j h => inj ((t i).symm.trans ((he.mpr h).trans (t j))),?_,?_,?_⟩
  · intro i
    exact ⟨hw i,(rescale_near hl).mp (by rw [t]; exact (mem i).2)⟩
  · intro z hz hn
    obtain ⟨i,hi⟩ := all _ (mem_image_of_mem _ hz) ((rescale_near hl).mpr hn)
    exact ⟨i,he.mp ((t i).trans hi)⟩
  intro i
  have a := ht i
  have er (p : Plane) : err 1 (ℓ⁻¹ • p) = err ℓ p := by
    simp [err,norm_smul,div_eq_inv_mul,abs_of_pos hl,mul_pow]
  rw [← t,← t] at a
  simp only [← smul_sub,er] at a
  refine ⟨a.1,a.2.1,?_⟩
  have c := rescale_cross (inv_pos.mpr hl) a.2.2
  simpa [hl.ne'] using c

theorem star (he : ε ≤ 1/1000) (hq : 0 < q) (hs : q ≤ 1/1000)
    (ht : q+5*ε ≤ τ) {ℓ : ℝ} (hl : 0 < ℓ) (i : α) (a : Good ℓ q (range f) (f i))
    (m : ∀ y ∈ range f, near ℓ (f i) y → Good ℓ q (range f) y) :
    Good ℓ τ (range g) (g i) := by
  let s := fun z : Plane => ℓ⁻¹ • z
  have rel : Relative ε (s ∘ f) (s ∘ g) := by
    intro i j
    simp only [Function.comp_apply,s,← smul_sub,norm_smul]
    rw [mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)
  apply unscale_good hl
  rw [← range_comp]
  refine rel.unit_star he hq hs ht i ?_ ?_
  · rw [range_comp]
    exact rescale_good hl a
  rw [range_comp]
  rintro _ ⟨x,hx,rfl⟩ hn
  exact rescale_good hl (m _ hx ((rescale_near hl).mp hn))

end Relative
end Orient.Rec
