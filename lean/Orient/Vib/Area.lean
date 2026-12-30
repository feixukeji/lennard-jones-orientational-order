import Orient.Vib.Frames

/-! Appendix C: linear stress and occupied area in spacing units. -/
noncomputable section
open LJ LJ.Local Real Orient.Rigid Finset
namespace Orient.Vib

def radial (d p : Plane) := inner ℝ d (p-d)

lemma radial_error (d p : Plane) (h : ‖d‖ = 1) :
    |(‖p‖-1)-radial d p| ≤ ‖p-d‖^2/2 := by
  have b := abs_norm_sub_norm_le p d
  rw [h] at b
  have w := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at w
  have e : (‖p‖-1)-radial d p = (‖p-d‖^2-(‖p‖-1)^2)/2 := by
    rw [radial,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
      h,real_inner_comm p d]
    ring
  rw [e,abs_of_nonneg (div_nonneg (sub_nonneg.mpr w) (by norm_num))]
  linarith [sq_nonneg (‖p‖-1)]

def triangleRadial (d p q : Plane) :=
  radial d p + radial (rot6 d) q + radial (rot6 d-d) (q-p)

lemma radial_identity (d p q : Plane) :
    triangleRadial d p q =
    √3 * (Local.cross p q-Local.cross (p-d) (q-rot6 d)) - 3/2*‖d‖^2 := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [triangleRadial,radial,inner_coord,norm_sq_coord,rot6_apply0,rot6_apply1,
    PiLp.sub_apply,Local.cross]
  ring_nf
  simp only [s]
  ring

/-- Twice the area divided by the area of a unit cell. -/
def triangleShare (p q : Plane) := 2*|Local.cross p q|/√3

lemma triangle_area (d p q : Plane) (hd : ‖d‖ = 1) (hp : 0 ≤ Local.cross p q) :
    |triangleRadial d p q-3/2*(triangleShare p q-1)| ≤
      ‖p-d‖^2+‖q-rot6 d‖^2 := by
  have c := cross_bound (p-d) (q-rot6 d)
  have a : 3/2*triangleShare p q = √3*Local.cross p q := by
    rw [triangleShare,abs_of_nonneg hp]
    field_simp
    nlinarith [congrArg (· * Local.cross p q) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  rw [radial_identity,hd,mul_sub (3/2:ℝ),a,
    show √3*(Local.cross p q-Local.cross (p-d) (q-rot6 d))-3/2*1^2 -
      (√3*Local.cross p q-3/2*1) = -(√3*Local.cross (p-d) (q-rot6 d)) by ring,
    abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have h : √3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  linarith [mul_le_mul h c (abs_nonneg _) (by norm_num),
    sq_nonneg (‖p-d‖-‖q-rot6 d‖)]

lemma area_sum {ι : Type} (T : Finset ι) (d p q : ι → Plane)
    (hd : ∀ i ∈ T, ‖d i‖ = 1) (hp : ∀ i ∈ T, 0 ≤ Local.cross (p i) (q i)) :
    |(∑ i ∈ T, triangleRadial (d i) (p i) (q i)) -
      3*((∑ i ∈ T, triangleShare (p i) (q i))/2-(T.card:ℝ)/2)| ≤
      ∑ i ∈ T, (‖p i-d i‖^2+‖q i-rot6 (d i)‖^2) := by
  have w := (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun i hi => triangle_area _ _ _ (hd i hi) (hp i hi)))
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at w
  convert w using 2
  ring

/-- In a full edge chart, reflection reverses the transverse and angle
terms. Rotation permutes the six radial coefficients. -/
theorem stress_coefficients {ι : Type} [Fintype ι]
    (A B C : Fin 6 → ι → ℝ) (flip : Fin 6 → Equiv.Perm ι)
    (turn : Fin 6 → Equiv.Perm ι)
    (hB : ∀ i k, B i (flip i k) = -B i k)
    (hC : ∀ i k, C i (flip i k) = -C i k)
    (hA : ∀ i k, A i (turn i k) = A 0 k)
    {l s : ℝ} (dilate : ∑ i, ∑ k, A i k = l*s) (i : Fin 6) (a b c : ℝ) :
    ∑ k, (A i k*a+B i k*b+C i k*c) = l*s/6*a := by
  have odd (f : ι → ℝ) (h : ∀ k, f (flip i k) = -f k) : ∑ k, f k = 0 := by
    have w := Equiv.sum_comp (flip i) f
    simp only [h,sum_neg_distrib] at w
    linarith
  have r (j : Fin 6) : ∑ k, A j k = ∑ k, A 0 k := by
    rw [← Equiv.sum_comp (turn j) (A j)]
    simp only [hA]
  have w : 6*(∑ k, A 0 k) = l*s := by
    rw [← dilate,sum_congr rfl (fun j _ => r j),sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat]
  simp only [sum_add_distrib,← sum_mul,odd (B i) (hB i),odd (C i) (hC i),
    zero_mul,add_zero]
  rw [r i,← w]; ring

end Orient.Vib
