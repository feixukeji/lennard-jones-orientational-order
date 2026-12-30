import Orient.Swap.Str.Rectangle

/-! The fourth moment needed in (wallcost) uses an elementary row and
column bound. No extension beyond the finite integer rectangle is made. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {I J : Finset ℤ} {V : Finset Lattice} {h : ℝ}

structure Block (h : ℝ) (I : Finset ℤ) : Prop where
  connected : Interval I
  lower : h ≤ I.card
  upper : (I.card:ℝ) ≤ 2*h

def normForm (h : ℝ) (V : Finset Lattice) (z : Patch) := mass₂ V z + h^2*gradient V z

lemma normForm_nn (h : ℝ) (V : Finset Lattice) (z : Patch) : 0 ≤ normForm h V z :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private def major (h : ℝ) (I : Finset ℤ) (u : ℤ → Plane) :=
  4*((∑ k ∈ I, ‖u k‖^2)+h^2*line I u)

private lemma major_nn (h : ℝ) (I : Finset ℤ) (u : ℤ → Plane) : 0 ≤ major h I u := by
  unfold major line
  positivity

private lemma point (hh : 0 < h) (a : Block h I) {i : ℤ} (hi : i ∈ I) (u : ℤ → Plane) :
    h*‖u i‖^2 ≤ major h I u := by
  have le (j) (hj : j ∈ I) :
      ‖u i‖^2 ≤ 2*(I.card*line I u) + 2*‖u j‖^2 := by
    have t := tri_sq (u i) (u j) 0
    rw [sub_zero,sub_zero] at t
    linarith [along a.connected hj hi u]
  have s := Finset.sum_le_sum le
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at s
  have n : 0 ≤ line I u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g := mul_le_mul_of_nonneg_right (show 2*h ≤ 4*(I.card:ℝ) by linarith [a.lower])
    (show 0 ≤ ∑ j ∈ I, ‖u j‖^2 by positivity)
  have k := mul_le_mul_of_nonneg_right a.upper
    (show 0 ≤ h*I.card*line I u by positivity)
  apply le_of_mul_le_mul_left _ (hh.trans_le a.lower)
  unfold major
  linarith only [g,k,mul_le_mul_of_nonneg_left s hh.le]

private lemma rows (I J : Finset ℤ) (z : Patch) (h : ℝ) :
    ∑ j ∈ J, major h I (fun i => z (i,j)) ≤ 4*normForm h (I ×ˢ J) z := by
  simp only [major,normForm,mass₂,Finset.sum_product_right,← Finset.mul_sum,Finset.sum_add_distrib]
  gcongr
  exact rows_le I J z

private lemma cols (I J : Finset ℤ) (z : Patch) (h : ℝ) :
    ∑ i ∈ I, major h J (fun j => z (i,j)) ≤ 4*normForm h (I ×ˢ J) z := by
  simp only [major,normForm,mass₂,Finset.sum_product,← Finset.mul_sum,Finset.sum_add_distrib]
  gcongr
  exact cols_le I J z

theorem sobolev (hh : 0 < h) (a : Block h I) (b : Block h J) (z : Patch) :
    h^2*(∑ v ∈ I ×ˢ J, ‖z v‖^4) ≤ 16*(normForm h (I ×ˢ J) z)^2 := by
  let R := fun j => major h I (fun i => z (i,j))
  let C := fun i => major h J (fun j => z (i,j))
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, C i*R j := by
      rw [Finset.sum_product,Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      convert! mul_le_mul (point hh b hj fun k => z (i,k)) (point hh a hi fun k => z (k,j))
        (by positivity) (major_nn ..) using 1
      ring
    _ = (∑ i ∈ I, C i) * ∑ j ∈ J, R j := by simp_rw [Finset.sum_mul,Finset.mul_sum]
    _ ≤ 4*normForm h (I ×ˢ J) z * (4*normForm h (I ×ˢ J) z) :=
      mul_le_mul (cols ..) (rows ..) (Finset.sum_nonneg fun _ _ => major_nn ..)
        (mul_nonneg (by norm_num) (normForm_nn ..))
    _ = _ := by ring

lemma holder (V : Finset Lattice) (W χ : Lattice → ℝ) (z : Patch) :
    (∑ v ∈ V, W v*χ v*‖z v‖^2)^4 ≤ (mass₂ V z)^2 *
      ((∑ v ∈ V, W v^4) * ∑ v ∈ V, ‖χ v • z v‖^4) := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq V (fun i => ‖z i‖)
    (fun i => W i*χ i*‖z i‖)
  have l := Finset.sum_mul_sq_le_sq_mul_sq V (fun i => W i^2)
    (fun i => ‖χ i • z i‖^2)
  have e : (∑ i ∈ V, W i*χ i*‖z i‖^2) = ∑ i ∈ V, ‖z i‖*(W i*χ i*‖z i‖) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have f : (∑ i ∈ V, (W i*χ i*‖z i‖)^2) = ∑ i ∈ V, W i^2 * ‖χ i • z i‖^2 := by
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,e]
  refine (pow_le_pow_left₀ (sq_nonneg _) c 2).trans ?_
  rw [mul_pow,f]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [← pow_mul] using l

theorem wall_holder (hh : 0 < h) (a : Block h I) (b : Block h J)
    (W χ : Lattice → ℝ) (z : Patch) {K A : ℝ} (ha : 0 ≤ A)
    (l : mass₂ (I ×ˢ J) z ≤ K)
    (g : normForm h (I ×ˢ J) (fun i => χ i • z i) ≤ K)
    (moment : 16*(∑ v ∈ I ×ˢ J, W v^4) ≤ h^2*A^4) :
    (∑ v ∈ I ×ˢ J, W v*χ v*‖z v‖^2) ≤ A*K := by
  have kn := (normForm_nn ..).trans g
  have s := sobolev hh a b (fun i => χ i • z i)
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg ha kn)
  refine (holder _ _ _ _).trans ?_
  have m := pow_le_pow_left₀ (show 0 ≤ mass₂ (I ×ˢ J) z from
    Finset.sum_nonneg fun _ _ => sq_nonneg _) l 2
  have t := s.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normForm_nn ..) g 2)
    (by norm_num))
  have e := mul_le_mul moment t (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right m (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*h^2)
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg K)]

end Orient.Swap.Str
