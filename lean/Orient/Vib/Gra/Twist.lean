import Orient.Vib.Gra.Stress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Principal signed rotations of the frames on opposite free spokes.
The sum without depth weights suffices for the stress expansion. -/
noncomputable section
open LJ LJ.Local Real Orient.Rigid Finset
open scoped Classical
namespace Orient.Vib

def principalTurn (x y : Plane) := (Z y/Z x).arg

lemma principal_spec {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    rotP (principalTurn x y) x = y ∧ |principalTurn x y| ≤ 2*‖y-x‖ := by
  let z := Z y/Z x
  have h : ‖z‖ = 1 := by simp [z,hx,hy]
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [h,Complex.ofReal_one,one_mul] at he
  have ne : Z x ≠ 0 := norm_ne_zero_iff.mp (by rw [Z.norm_map,hx]; norm_num)
  have e : Complex.exp (z.arg*Complex.I) * Z x = Z y := by
    rw [he,div_mul_cancel₀ _ ne]
  constructor
  · apply Z.injective
    rw [Z_rot,circleMap,Complex.ofReal_one,one_mul,zero_add]
    exact e
  have a : ‖y-x‖ = |2*sin (z.arg/2)| := by
    rw [← Z.norm_map (y-x),map_sub,← e,← sub_one_mul,norm_mul,Z.norm_map,hx,mul_one,
      mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have b := Real.mul_abs_le_abs_sin (x := z.arg/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Complex.abs_arg_le_pi z])
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,
    div_le_iff₀ pi_pos] at b
  rw [a,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change |z.arg| ≤ _
  linarith [mul_le_mul_of_nonneg_left pi_lt_four.le (abs_nonneg (sin (z.arg/2)))]

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
namespace Fans
variable (f : Fans b p y l) (a : Fin b.free → ℝ)

def direction (e : Spoke b) := (rotP (a e.1)).symm (T (eu e.2))

def mismatch (e : Spoke b) := ‖l⁻¹ • f.step e - direction a e‖

def rotation (e : Spoke b) :=
  if f.Opposite e (f.back e) then principalTurn (direction a e) (-direction a (f.back e)) else 0

lemma mismatch_sum : ∑ e, f.mismatch a e ^ 2 = spokeError f a := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  unfold mismatch direction
  rw [← (rotP (a i)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma rotation_bound (e : Spoke b) :
    f.rotation a e ^ 2 ≤ 8*(f.mismatch a e ^ 2+f.mismatch a (f.back e)^2) := by
  unfold rotation
  split
  · rename_i h
    have r := (principal_spec (x := direction a e) (y := -direction a (f.back e))
      (by simp [direction,unit_norm]) (by simp [direction,unit_norm])).2
    have u : ‖-direction a (f.back e) - direction a e‖ ≤ f.mismatch a e + f.mismatch a (f.back e) := by
      unfold mismatch
      rw [h.1,smul_neg,show -(l⁻¹ • f.step e)-direction a (f.back e) =
        -(l⁻¹ • f.step e+direction a (f.back e)) by abel,norm_neg,add_comm]
      have w := norm_sub_le_norm_sub_add_norm_sub (-direction a (f.back e))
        (l⁻¹ • f.step e) (direction a e)
      rw [norm_sub_rev (-direction a (f.back e)) (l⁻¹ • f.step e),sub_neg_eq_add] at w
      exact w
    have s := pow_le_pow_left₀ (abs_nonneg _) (r.trans (mul_le_mul_of_nonneg_left u
      (by norm_num : (0:ℝ) ≤ 2))) 2
    rw [sq_abs] at s
    linarith [sq_nonneg (f.mismatch a e-f.mismatch a (f.back e))]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  positivity

lemma rotation_sum (c : Labels (b := b) (p := p) (y := y)) :
    ∑ e, f.rotation a e ^ 2 ≤ 16*spokeError f a := by
  let σ : Equiv.Perm (Spoke b) := ⟨f.back,f.back,f.involutive c,f.involutive c⟩
  have e : ∑ e, f.mismatch a (f.back e)^2 = ∑ e, f.mismatch a e^2 :=
    Equiv.sum_comp σ (fun e => f.mismatch a e^2)
  have h := sum_le_sum (s := univ) fun i _ => f.rotation_bound a i
  rw [← mul_sum,sum_add_distrib,e,f.mismatch_sum] at h
  linarith

end Fans

theorem Occupied.initial_frame {f : Fans b p y l} (h : Occupied b p y l q f)
    (c : Fans.Labels (b := b) (p := p) (y := y)) :
    ∃ g : MovingFrame f, g.twist = f.rotation g.angle ∧
      ∀ v, (g.path v).energy ≤ 4998*deviation p l q (b.placed p y) := by
  obtain ⟨a,ha⟩ := h.fit
  let g : MovingFrame f := ⟨c,a,f.rotation a⟩
  refine ⟨g,rfl,fun v => ?_⟩
  rw [g.path_energy]
  dsimp only [g]
  linarith [f.rotation_sum a c]

end Orient.Vib
