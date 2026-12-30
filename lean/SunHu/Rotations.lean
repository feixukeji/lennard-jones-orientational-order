import SunHu.Directions

/-! Circular order of spokes and covariance of the mark under all
rotations, including angles crossing the argument cut. -/
open Real LJ LJ.Local Finset
open scoped Classical
noncomputable section
namespace SunHu

def arc (x y : ℝ) := if x < y then y-x else y-x+2*π

theorem arc_mem {x y : ℝ} (hx : x ∈ Set.Ioc (-π) π) (hy : y ∈ Set.Ioc (-π) π) :
    -π < arc x y - π ∧ arc x y - π ≤ π := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  unfold arc
  split <;> constructor <;> linarith

theorem arc_val (x y : ℝ) : (arc x y : Angle) = (y : Angle) - (x : Angle) := by
  unfold arc
  split <;> simp [Angle.coe_sub,Angle.coe_add,Angle.coe_two_pi]

theorem arc_character {x y z : ℝ}
    (hx : x ∈ Set.Ioc (-π) π) (hy : y ∈ Set.Ioc (-π) π)
    (hz : z ∈ Set.Ioc (-π) π) :
    inArc x y z ↔ x ≠ y ∧ arc x z < arc x y := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  obtain ⟨e,f⟩ := hz
  unfold inArc arc
  split_ifs <;> grind

theorem ray_rot (θ : ℝ) {x : Plane} (nx : x ≠ 0) :
    (ray (rotP θ x) : Angle) = ((Complex.exp (θ*Complex.I)).arg : Angle) + (ray x : Angle) := by
  rw [ray,toC_rotP,Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) (toC_ne nx)]
  rfl

theorem arc_rot (θ : ℝ) {x y : Plane} (nx : x ≠ 0) (ny : y ≠ 0) :
    arc (ray (rotP θ x)) (ray (rotP θ y)) = arc (ray x) (ray y) := by
  have a (x y : Plane) := Angle.toReal_coe_eq_self_iff.mpr
    (arc_mem (Complex.arg_mem_Ioc (toC x)) (Complex.arg_mem_Ioc (toC y)))
  apply (sub_left_injective (b:=π))
  dsimp only [ray]
  rw [← a (rotP θ x) (rotP θ y),←a x y,Angle.coe_sub,Angle.coe_sub,
    arc_val,arc_val]
  have e := ray_rot θ nx
  have f := ray_rot θ ny
  unfold ray at e f
  rw [e,f,add_sub_add_left_eq_sub]

theorem ray_eq_rot (θ : ℝ) {x y : Plane} (nx : x ≠ 0) (ny : y ≠ 0) :
    ray (rotP θ x) = ray (rotP θ y) ↔ ray x = ray y := by
  have e (x y : Plane) : ray x = ray y ↔ (ray x : Angle) = (ray y : Angle) := by
    refine ⟨fun h => congrArg _ h,fun h => ?_⟩
    have a (v : Plane) : (ray v : Angle).toReal = ray v :=
      Angle.toReal_coe_eq_self_iff.mpr (Complex.arg_mem_Ioc _)
    rw [←a x,←a y,h]
  rw [e,e x y,ray_rot θ nx,ray_rot θ ny,add_right_inj]

theorem order_rot (θ : ℝ) {x y z : Plane} (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) :
    inArc (ray (rotP θ x)) (ray (rotP θ y)) (ray (rotP θ z)) ↔
      inArc (ray x) (ray y) (ray z) := by
  have m (a : Plane) : ray a ∈ Set.Ioc (-π) π := Complex.arg_mem_Ioc _
  rw [arc_character (m _) (m _) (m _),arc_character (m x) (m y) (m z),
    arc_rot θ nx nz,arc_rot θ nx ny,ne_eq,ray_eq_rot θ nx ny,ne_eq]




theorem regular_rot (θ l q : ℝ) (s : Finset Plane) (p : ∀ x ∈ s, x ≠ 0) :
    regular l q (s.image (rotP θ)) ↔ regular l q s := by
  have a (v : Plane) : lengthOK l q (rotP θ v) ↔ lengthOK l q v := by simp [lengthOK]
  have g (x y : Plane) : lengthOK l q (rotP θ y-rotP θ x) ↔ lengthOK l q (y-x) := by
    rw [←map_sub,a]
  simp only [regular,card_image_of_injective _ (rotP θ).injective,forall_mem_image,a,
    g,(rotP θ).injective.eq_iff]
  apply and_congr_right
  intro _
  refine forall_congr' fun x => forall_congr' fun hx => and_congr_right fun _ =>
    forall_congr' fun y => forall_congr' fun hy => or_congr_right ?_
  rw [ne_eq,ray_eq_rot θ (p x hx) (p y hy)]
  apply and_congr_right
  intro _
  apply imp_congr_left
  exact forall_congr' fun z => forall_congr' fun hz =>
    not_congr (order_rot θ (p _ hx) (p _ hy) (p _ hz))

def phase (θ : ℝ) := Complex.exp (θ*Complex.I)^6

theorem sixth_rot (θ : ℝ) (x : Plane) :
    sixth (rotP θ x) = phase θ * sixth x := by
  unfold sixth phase unitBond
  rw [toC_rotP,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,mul_div_assoc,mul_pow]

theorem mark_rot (θ l q : ℝ) (s : Finset Plane) (p : ∀ x ∈ s, x ≠ 0) :
    starMark l q (s.image (rotP θ)) = phase θ * starMark l q s := by
  simp only [starMark,regular_rot θ l q s p]
  split
  · rw [sum_image (rotP θ).injective.injOn]
    simp_rw [sixth_rot]
    rw [←mul_sum,mul_div_assoc]
  · rw [mul_zero]

open MeasureTheory
open scoped ENNReal

def rotate (θ : ℝ) (X : Config) : Config :=
  ⟨(rotP θ) '' X.1, fun r => by
    refine ((X.2 r).image (rotP θ)).subset ?_
    rintro _ ⟨⟨x,hx,rfl⟩,b⟩
    exact ⟨x,⟨hx,by simpa only [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map] using b⟩,rfl⟩⟩

theorem rotate_meas (θ : ℝ) : Measurable (rotate θ) := by
  apply Config.measurable_of_meas
  intro A ha
  have e (X : Config) : (rotate θ X).meas A = X.meas ((rotP θ) ⁻¹' A) := by
    rw [←lintegral_indicator_one ha,←lintegral_indicator_one ((rotP θ).continuous.measurable ha),
      Config.lintegral_meas,Config.lintegral_meas]
    exact ((Equiv.Set.image (rotP θ) X.1 (rotP θ).injective).tsum_eq
      (fun y : (rotate θ X).1 => A.indicator (1 : Plane → ℝ≥0∞) y.val)).symm
  simp only [e]
  exact Config.measurable_meas_set measurable_id (measurable_snd ((rotP θ).continuous.measurable ha))

theorem mem_rotate (θ : ℝ) (X : Config) (x : Plane) :
    rotP θ x ∈ (rotate θ X).1 ↔ x ∈ X.1 :=
  (rotP θ).injective.mem_set_image

theorem shift_rotate (θ : ℝ) (X : Config) (x : Plane) :
    (rotate θ X).shift (rotP θ x) = rotate θ (X.shift x) := by
  apply Config.ext'
  simp only [rotate,Config.shift,Set.image_image,map_add]

theorem b_rotate (θ l q : ℝ) (X : Config) (x : Plane) :
    b l q (rotate θ X) (rotP θ x) = phase θ * b l q X x := by
  have e (S : Config) :
      (ringWindow l).points (rotate θ S) = ((ringWindow l).points S).image (rotP θ) := by
    ext y
    obtain ⟨y,rfl⟩ := (rotP θ).surjective y
    rw [Window.mem_points,mem_rotate,mem_image]
    simp [ringWindow,(rotP θ).injective.eq_iff]
  unfold b
  rw [← map_neg,shift_rotate,e]
  exact mark_rot _ _ _ _ fun _ h => ((Window.mem_points _ _ _).mp h).2.2

end SunHu

