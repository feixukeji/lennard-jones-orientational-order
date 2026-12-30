import Orient.Rec.Fibre.SquareRigidity

/-! Operator estimates for one face in lattice coordinates. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Rigid

lemma op_E (a b) : op a b E = a := by simp [op_apply,U_eq,V_eq,E]
lemma op_J (a b) : op a b J = (Real.sqrt 3)⁻¹ • ((2:ℝ) • b - a) := by
  simp [op_apply,U_eq,V_eq,J,div_eq_mul_inv]
  module

lemma op_sub (a b c d) : op (a-c) (b-d) = op a b - op c d := by
  ext x : 1
  simp only [op_apply,sub_apply,smul_sub]
  abel

lemma op_neg (a b) : op (-a) (-b) = -op a b := by
  ext x : 1; simp [op_apply,add_comm]

lemma op_smul (t : ℝ) (a b) : op (t • a) (t • b) = t • op a b := by
  ext x : 1; simp only [op_apply,smul_apply]; module

lemma op_bound (a b) : ‖op a b‖ ≤ 2*‖a‖+2*‖b‖ := by
  have u : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have v := inv_le_one_of_one_le₀ u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have m : |U x| ≤ 2*‖x‖ := by
    rw [U_eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < (Real.sqrt 3)⁻¹)]
    linarith [PiLp.norm_apply_le x 0,PiLp.norm_apply_le x 1,
      mul_le_mul_of_nonneg_right v (abs_nonneg (x 1)),Real.norm_eq_abs (x 0),Real.norm_eq_abs (x 1)]
  have n : |V x| ≤ 2*‖x‖ := by
    rw [V_eq,abs_mul,abs_of_pos (by positivity : 0 < 2/Real.sqrt 3),div_eq_mul_inv]
    have t := PiLp.norm_apply_le x 1
    rw [Real.norm_eq_abs] at t
    linarith [mul_le_mul_of_nonneg_right v (abs_nonneg (x 1))]
  rw [op_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right m (norm_nonneg a),mul_le_mul_of_nonneg_right n (norm_nonneg b)]

lemma op_basis (A : Rigid.Op) : op (A E) (A (rot6 E)) = A := by
  ext x : 1
  rw [op_apply,← map_smul,← map_smul,← map_add]
  congr 1
  apply plane_ext <;> simp [U_eq,V_eq,E,rot6_apply0,rot6_apply1] <;> field_simp
  ring

lemma op_rot (t : ℝ) : op (rotP t E) (rot6 (rotP t E)) = Q t := by
  rw [← rotP_rot6]; exact op_basis (Q t)

lemma face_strain {a b : Plane} {e : ℝ} (ha : |‖a‖-1| ≤ 2*e) (hb : ‖b-rot6 a‖ ≤ 2*e) :
    strain (op a b) ≤ 144*e^2 := by
  obtain ⟨t,h⟩ := Rigid.turn a
  have u : ‖a-rotP t E‖ ≤ 2*e := by
    conv_lhs => arg 1; lhs; rw [← h]
    rw [← map_sub,LinearIsometryEquiv.norm_map,show ‖a‖ • E - E = (‖a‖-1) • E by rw [sub_smul,one_smul],
      norm_smul,norm_E,mul_one,Real.norm_eq_abs]
    exact ha
  have v : ‖b-rot6 (rotP t E)‖ ≤ 4*e := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (rot6 a) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]; linarith
  apply (strain_le (op a b) t).trans
  rw [← op_rot,← op_sub]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((op_bound _ _).trans
    (show 2*‖a-rotP t E‖ + 2*‖b-rot6 (rotP t E)‖ ≤ 12*e by linarith)) 2).trans_eq (by ring)

def reflect : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => !₂[x 0,-x 1]
      map_add' := fun x y => by apply plane_ext <;> simp [add_comm]
      map_smul' := fun r x => by apply plane_ext <;> simp
      norm_map' := fun x => by
        apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        simp [norm_sq_coord] }
    rfl

lemma reflect_turn (a : Plane) : rot6 (reflect (rot6 a)) = reflect a := by
  have m (x) : reflect x = !₂[x 0,-x 1] := rfl
  apply plane_ext <;> simp [m,rot6_apply0,rot6_apply1] <;>
    nlinarith [congrArg (· * a 0) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)),
      congrArg (· * a 1) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

def mirror (b : Bool) := if b then reflect else LinearIsometryEquiv.refl ℝ Plane

def scaled (ℓ : ℝ) (b : Bool) (a : Plane) := ℓ⁻¹ • mirror b a

lemma scaled_sub (ℓ : ℝ) (b : Bool) (x y : Plane) :
    scaled ℓ b x - scaled ℓ b y = scaled ℓ b (x-y) := by simp [scaled,map_sub,smul_sub]

lemma scaled_neg (ℓ : ℝ) (b : Bool) (x : Plane) : scaled ℓ b (-x) = -scaled ℓ b x := by
  simp [scaled]

lemma scaled_norm {ℓ : ℝ} (hl : 0 < ℓ) (b : Bool) (x : Plane) :
    ‖scaled ℓ b x‖ = ℓ⁻¹*‖x‖ := by
  rw [scaled,norm_smul,LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (inv_pos.mpr hl).le]

lemma scaled_step {ℓ : ℝ} (hl : 0 < ℓ) (b : Bool) (x y : Plane) :
    ‖scaled ℓ b y-rot6 (scaled ℓ b x)‖ =
    ℓ⁻¹*(if b then ‖x-rot6 y‖ else ‖y-rot6 x‖) := by
  unfold scaled
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
  cases b
  · rfl
  simp only [mirror,↓reduceIte]
  conv_lhs => rhs; arg 1; lhs; rw [← reflect_turn y]
  rw [← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]

end Orient.Rec.Fibre.Mesh
