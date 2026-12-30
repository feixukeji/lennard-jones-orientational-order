import Order.EndpointPrice
import Orient.Swap.Loc.Taper

noncomputable section
open Real Filter
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def shoulder (R k : ℕ) := root8 R^7 / width R k

variable {a : Params} {B : ℝ} {R j k s : ℕ}

def stripScale (a : Params) (B : ℝ) :=
  1 ≤ a.b^2*a.β ∧ ∀ j, let R := a.R j
    8 ≤ root8 R ∧ 1024*B*a.C ≤ a.b*root8 R ∧
    ∀ k ≤ last a j, 0 < width R k →
      (4*shoulder R k)^192 * root8 R^144 ≤ 1

lemma shoulder_power (hw : 0 < width R k) (hr : 1 ≤ root8 R)
    (size : (160:ℕ)^32*(1+k)^64 ≤ R) :
    (4*shoulder R k)^192 * root8 R^144 ≤ 1 := by
  let r := root8 R
  let w := (width R k:ℝ)
  let b := 160*(1+(k:ℝ))^2
  have p : 0 < r := zero_lt_one.trans_le hr
  have q : 0 < w := by unfold w; positivity
  have bn : 0 ≤ b := by unfold b; positivity
  have h : b^4 ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) p.le
    rw [← pow_mul,show r^8 = R from root8_pow _,show 4*8 = 32 from rfl]
    unfold b
    rw [mul_pow,← pow_mul]
    exact_mod_cast size
  have u : 4*r^8 ≤ b*w := by
    unfold r b w
    rw [root8_pow]
    linarith only [width_lower hw]
  have shift : 4*shoulder R k*r ≤ b := by
    change 4*(r^7/w)*r ≤ b
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ q]
    linarith only [u]
  have pos : 0 ≤ 4*shoulder R k := by unfold shoulder root8; positivity
  have small : (4*shoulder R k)^4*r^3 ≤ 1 := by
    apply le_of_mul_le_mul_right _ p
    rw [mul_assoc,← pow_succ,one_mul,← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg pos p.le) shift 4).trans h
  have f := pow_le_one₀ (mul_nonneg (pow_nonneg pos 4) (pow_nonneg p.le 3)) small (n := 48)
  rw [mul_pow,← pow_mul,← pow_mul] at f
  exact f

lemma strip_scale (w : Window) (B : ℝ) :
    ∀ᶠ a in table w, Numeric a → stripScale a B := by
  have raw : ∀ᶠ a in table w,
      1 ≤ a.b^2*a.β ∧ 0 < a.b ∧ (1024*B*a.C/a.b)^8 ≤ a.β ∧ 8^8 ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 9 < 26) 0] with f pos
    let b := (f 9)⁻¹
    have bp : 0 < b := inv_pos.mpr pos
    filter_upwards [eventually_ge_atTop (1/b^2),eventually_ge_atTop ((1024*B*f 23/b)^8),
      eventually_ge_atTop ((8:ℝ)^8)] with β h i j
    exact fun _ _ => ⟨(div_le_iff₀' (by positivity : 0 < b^2)).mp h,bp,i,j⟩
  filter_upwards [raw,all_levels w 64 (fun _ => 160^32)] with a f levels
  intro n
  refine ⟨f.1,fun j => ?_⟩
  have d : ∀ x : ℝ, x^8 ≤ a.β → x ≤ root8 (a.R j) := fun x hx =>
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by unfold root8; positivity)
      ((hx.trans (radius_ge n j)).trans_eq (root8_pow _).symm)
  have big := d _ f.2.2.2
  exact ⟨big,(div_le_iff₀' f.2.1).mp (d _ f.2.2.1),
    fun k hk hw => shoulder_power hw (by linarith) (levels n j k hk)⟩

lemma close_shoulder (big : 8 ≤ root8 R) (hs : (s:ℝ) ≤ root8 R^6) (hw : 0 < width R k)
    (power : (4*shoulder R k)^192 * root8 R^144 ≤ 1) :
    8*s ≤ width R k ∧ 2*(4*(s:ℝ)/width R k) ≤ shoulder R k := by
  have b : 8*(s:ℝ) ≤ root8 R^7 := by
    rw [pow_succ']
    exact mul_le_mul big hs (by positivity) (by linarith)
  have u : 4*shoulder R k ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 192 ≠ 0) zero_le_one
    rw [one_pow]
    exact (le_mul_of_one_le_right (by unfold shoulder root8; positivity)
      (one_le_pow₀ (n := 144) (show 1 ≤ root8 R by linarith))).trans power
  unfold shoulder at u ⊢
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at u
  refine ⟨?_,?_⟩
  · exact_mod_cast (show 8*(s:ℝ) ≤ width R k by linarith [Nat.cast_nonneg (α := ℝ) s])
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [b]) (by positivity)

end Orient.Swap.Str
