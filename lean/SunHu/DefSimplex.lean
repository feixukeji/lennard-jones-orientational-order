import SunHu.DefTwelve

/-! Nonintersection of short simplices. A signed difference of
barycentric weights has zero mass and first moment. At a point of
maximal positive difference its squared-distance potential would
be strictly negative. Reversing the two simplices gives a contradiction. -/
open LJ Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex

variable {ι : Type} {S : Finset ι} {w : ι → ℝ} {x : ι → Plane}

def moment (S : Finset ι) (x : ι → Plane) (w : ι → ℝ) :=
  ∑ i ∈ S, w i*‖x i‖^2

theorem moment_eq (h : ∑ i ∈ S, w i = 0) (e : ∑ i ∈ S, w i • x i = 0)
    (z : Plane) :
    moment S x w = ∑ i ∈ S, w i*‖x i-z‖^2 := by
  have q := congrArg (fun u : Plane => inner ℝ u z) e
  simp only [sum_inner,real_inner_smul_left,inner_zero_left] at q
  have t (i) :
      w i*‖x i-z‖^2 = w i*‖x i‖^2 - 2*(w i*inner ℝ (x i) z)+w i*‖z‖^2 := by
    rw [norm_sub_sq_real]
    ring
  simp_rw [t]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,q,h,mul_zero,zero_mul,sub_zero,
    add_zero,moment]

theorem negative (h : ∑ i ∈ S, w i = 0) (e : ∑ i ∈ S, w i • x i = 0)
    (card : S.card ≤ 6)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 49/50 ≤ ‖x i-x j‖^2)
    (pos : ∀ i ∈ S, ∀ j ∈ S, 0 < w i → 0 < w j → ‖x i-x j‖^2 ≤ 51/50)
    {i : ι} (hi : i ∈ S) (hp : 0 < w i) :
    moment S x w < 0 := by
  obtain ⟨j,hj,k⟩ := exists_max_image S w ⟨i,hi⟩
  have jp := hp.trans_le (k _ hi)
  have step (l) (hl : l ∈ S) : w l*‖x l-x j‖^2 ≤
      w l*(49/50) + w j/25 - (if j = l then w j*(49/50) else 0) := by
    by_cases a : j = l
    · subst l
      rw [ite_eq_left rfl,sub_self,norm_zero]
      linarith
    rw [ite_eq_right a]
    rcases le_or_gt (w l) 0 with b|b
    · linarith [mul_le_mul_of_nonpos_left (sep _ hl _ hj (Ne.symm a)) b]
    · linarith [mul_le_mul_of_nonneg_left (pos _ hl _ hj b jp) b.le,k _ hl]
  rw [moment_eq h e (x j)]
  apply lt_of_le_of_lt (sum_le_sum step)
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,h,sum_const,nsmul_eq_mul,
    sum_ite_eq,ite_eq_left hj]
  have b : (S.card:ℝ) ≤ 6 := by exact_mod_cast card
  linarith [mul_le_mul_of_nonneg_right b jp.le]

theorem determinate (h : ∑ i ∈ S, w i = 0) (e : ∑ i ∈ S, w i • x i = 0)
    (card : S.card ≤ 6)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 49/50 ≤ ‖x i-x j‖^2)
    (pos : ∀ i ∈ S, ∀ j ∈ S, 0 < w i → 0 < w j → ‖x i-x j‖^2 ≤ 51/50)
    (neg : ∀ i ∈ S, ∀ j ∈ S, w i < 0 → w j < 0 → ‖x i-x j‖^2 ≤ 51/50)
    (i : ι) (hi : i ∈ S) : w i ≤ 0 := by
  by_contra! p
  have a := negative h e card sep pos hi p
  have d : ∃ j ∈ S, w j < 0 := by
    by_contra! k
    linarith [single_le_sum k hi]
  obtain ⟨j,hj,t⟩ := d
  have v := negative (w:=fun i => -w i) (by rw [sum_neg_distrib,h,neg_zero])
    (by simp only [neg_smul,sum_neg_distrib,e,neg_zero]) card sep
    (fun i hi j hj h k => neg _ hi _ hj (neg_pos.mp h) (neg_pos.mp k)) hj (neg_pos.mpr t)
  simp only [moment,neg_mul,sum_neg_distrib] at v
  unfold moment at a
  linarith

end SunHu.Defect.Hex
