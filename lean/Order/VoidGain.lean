import Order.LossRegion
import Order.VoidArea
import Order.VoidTransport
import Order.VoidVolume

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

lemma void_gain {r : Run} {j : ℕ} {p : Period} {b : Record} {X : Cloud}
    {N : ℕ → Finset Plane} {x : b.Space} (hx : r.admissible j p X)
    (hr : LargeR r.a) (net : Hierarchy p (step r j) (active r j p X) N)
    (he : 0 ≤ r.a.ε) (small : r.a.ε ≤ 1/1000) (rel : b.rel p r.a.ε b.lift x)
    (pins : univ.image b.pin = fixed r j p X)
    (placed : b.placed p b.lift = X.image (fun u => (u.1,∅)))
    (eta : 0 < r.a.η) (hq : r.a.analytic ≤ 1/100)
    (sep : separated p r.a.η (b.placed p x)) :
    let Y := b.placed p x
    ∑ u ∈ allRings r j p X N, ringLoss r j p X Y u ≤ lossAt r j p Y := by
  intro Y
  let S := (allRings r j p X N).filter (vacant r j p X)
  have hl := spacing_pos hx
  have big (i) : r.spacing j ≤ step r j i := by
    unfold step
    linarith only [mul_le_mul_of_nonneg_right (hr i).1 hl.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r.a.buffer) hl.le,hl]
  have room : 2*r.spacing j < p.L := by
    have h := big j
    unfold step at h
    rw [hx.1,Params.M,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h,hl]
  have sub (u) (hu : u ∈ S) : u.2 ∈ centres p (step r j) N u.1 :=
    (mem_filter.mp (in_rings.mp (mem_filter.mp hu).1).2).1
  obtain ⟨D,mD,inc,clear,area⟩ := void_volume (Y := Y) hl room net S sub (by
    intro u hu
    obtain ⟨m,w,l,h,empty⟩ := mem_filter.mp hu
    have pin : u.2 ∈ univ.image b.pin := pins.symm ▸ centre_fixed hx net m
    obtain ⟨v,e,far⟩ := void_transport (w := w) hl he small pin rel (by
      rw [placed]
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact empty z hz)
    rw [abs_le] at e
    exact ⟨v,by linarith only [l,e.1,big u.1,hl],by linarith only [h,e.2,big u.1,hl],far⟩)
  have bound := Faces.void_area hl hq eta.le sep placed_domain hx.1 mD inc clear
  rw [← area] at bound
  have fee : (S.card:ℝ) ≤ (r.a.M j:ℝ)^2 - covered p (r.spacing j) r.a.analytic Y ∅ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < √3/2*(r.spacing j)^2)
    refine le_trans ?_ bound
    rw [mul_comm _ (S.card:ℝ)]
    have h : √3/2 ≤ π := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),pi_gt_three]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (Nat.cast_nonneg _)
  unfold ringLoss lossAt
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,add_sub_assoc]
  exact add_le_add (band_total net Y) fee

end Orient.Rec
