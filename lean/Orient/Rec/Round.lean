import Orient.Rec.Decode
import Orient.Rigid.Plane

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Concrete.Code

lemma reduce_translation (b : Plane) : ∃ w, ‖b-triPoint 1 w‖ ≤ 2 := by
  let y := 2*b 1/Real.sqrt 3
  let x := b 0 - y/2
  refine ⟨(⌊x⌋,⌊y⌋),?_⟩
  have t : b 1 = Real.sqrt 3/2*y := by
    unfold y
    have : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  have a : |b 0 - (⌊x⌋ + (⌊y⌋:ℝ)/2)| ≤ 3/2 := by
    have e : b 0 = x + y/2 := by unfold x; ring
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x,Int.floor_le y,Int.lt_floor_add_one x,Int.lt_floor_add_one y]
  have c : |b 1-Real.sqrt 3/2*⌊y⌋| ≤ 1 := by
    have g : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith [Int.floor_le y,Int.lt_floor_add_one y,Real.sqrt_nonneg 3]
  have A := pow_le_pow_left₀ (abs_nonneg _) a 2
  have C := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at A C
  apply le_of_sq_le_sq _ (by norm_num)
  simp [norm_sq_coord,triPoint]
  linarith

lemma angle_grid {δ : ℝ} (h : 0 < δ) (hs : δ ≤ 1) (θ : ℝ) :
    ∃ i : ℤ, |i*δ| ≤ 7 ∧ ∀ x : Plane, dist (rotP θ x) (rotP (i*δ) x) ≤ δ*‖x‖ := by
  let k := -⌊θ/(2*Real.pi)+1/2⌋
  let a := θ+(k:ℝ)*(2*Real.pi)
  let i := ⌊a/δ+1/2⌋
  have hπ := Real.pi_pos
  have h₁ : |a| ≤ Real.pi := by
    have e := Int.floor_le (θ/(2*Real.pi)+1/2)
    have f := Int.lt_floor_add_one (θ/(2*Real.pi)+1/2)
    unfold a k
    rw [Int.cast_neg,abs_le]
    have e' := (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp
      (show (⌊θ/(2*Real.pi)+1/2⌋:ℝ)-1/2 ≤ θ/(2*Real.pi) by linarith)
    have f' := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp
      (show θ/(2*Real.pi) < (⌊θ/(2*Real.pi)+1/2⌋:ℝ)+1/2 by linarith)
    constructor <;> linarith
  have h₂ : |a - i*δ| ≤ δ/2 := by
    have e := Int.floor_le (a/δ+1/2)
    have f := Int.lt_floor_add_one (a/δ+1/2)
    have g := (le_div_iff₀ h).mp (show (i:ℝ)-1/2 ≤ a/δ by unfold i; linarith)
    have u := (div_lt_iff₀ h).mp (show a/δ < (i:ℝ)+1/2 by unfold i; linarith)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨i,?_,fun x => ?_⟩
  · obtain ⟨u,v⟩ := abs_le.mp h₁
    obtain ⟨s,t⟩ := abs_le.mp h₂
    rw [abs_le]
    constructor <;> linarith [Real.pi_lt_four]
  rw [Rigid.rot_gap]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have a₁ := (Real.abs_cos_sub_cos_le _ _).trans h₂
  have a₂ := (Real.abs_sin_sub_sin_le _ _).trans h₂
  have u := pow_le_pow_left₀ (abs_nonneg _) a₁ 2
  have v := pow_le_pow_left₀ (abs_nonneg _) a₂ 2
  simp only [sq_abs,a,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi] at u v
  apply le_of_sq_le_sq _ h.le
  simp [dist_eq_norm,norm_sq_coord,Rigid.E,rotP_apply0,rotP_apply1]
  linarith [sq_nonneg δ]

lemma transl_grid {δ : ℝ} (h : 0 < δ) (x : Plane) :
    let z := round δ x
    ‖x-δ • !₂[(z.1:ℝ),(z.2:ℝ)]‖ ≤ 2*δ := by
  have e (a : ℝ) : (a-δ*⌊a/δ⌋)^2 ≤ δ^2 := by
    have l := (le_div_iff₀ h).mp (Int.floor_le (a/δ))
    have u := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (a/δ))
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  apply le_of_sq_le_sq _ (by positivity)
  simp [norm_sq_coord,round]
  linarith [e (x 0),e (x 1),sq_nonneg δ]

lemma quantize {a : Params} {u : ℝ} (hp : 0 < prec a) (hs : prec a ≤ 1) (hu : 0 < u)
    (b : Plane) (θ : ℝ) :
    ∃ (w : Lattice) (d : Lattice × ℤ), ‖predict a u d 0‖ ≤ 2+10*prec a*u ∧
      |(d.2:ℝ)*prec a| ≤ 7 ∧ ∀ x : Plane, ‖x‖ ≤ 6*u →
        dist (b+rotP θ x-triPoint 1 w) (predict a u d x) ≤ 8*prec a*u := by
  obtain ⟨w,hw⟩ := reduce_translation b
  obtain ⟨i,hi,hr⟩ := angle_grid hp hs θ
  let t := b-triPoint 1 w
  let h := prec a*u
  let z := round h t
  let P : Plane := h • !₂[(z.1:ℝ),(z.2:ℝ)]
  have ht : ‖t-P‖ ≤ 2*h := transl_grid (mul_pos hp hu) t
  refine ⟨w,(z,i),?_,hi,fun x hx => ?_⟩
  · simp only [predict,map_zero,add_zero]
    change ‖P‖ ≤ _
    have y := norm_sub_le t (t-P)
    rw [sub_sub_cancel] at y
    change ‖t‖ ≤ 2 at hw
    unfold h at ht
    linarith [mul_pos hp hu]
  rw [add_sub_right_comm]
  refine (dist_add_add_le t _ P _).trans ?_
  rw [dist_eq_norm t P]
  have g := (hr x).trans (mul_le_mul_of_nonneg_left hx hp.le)
  unfold h at ht
  linarith

end Orient.Concrete.Code
