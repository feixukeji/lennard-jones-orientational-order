import Order.MiddleLoad
import Order.StripRadius

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def stripRow (a : Params) (j n : ℕ) (both : Bool) (i : Index a j) (X Y : Patch) :=
  weightRow a j (middleWeight a j) (middleScale a j) i (strips (a.R j) (n+1) both)
    (chi ∘ coord (a.R j) (n+1) both) X Y

variable {a : Params} {j n : ℕ} {both : Bool}

private lemma row_term_nonneg (i : Index a j) (X Y : Patch) (v : Lattice)
    (hv : v ∈ strips (a.R j) (n+1) both) :
    0 ≤ middleWeight a j v i * middleScale a j i * (chi ∘ coord (a.R j) (n+1) both) v *
      ‖X v-Y v‖^2 := by
  have pos := chi_pos (ramp_on hv)
  simp only [middleWeight, middleScale, Function.comp_apply]
  split <;> positivity

lemma row_nonneg (i : Index a j) (X Y : Patch) :
    0 ≤ stripRow a j n both i X Y := by
  exact Finset.sum_nonneg (row_term_nonneg i X Y)

theorem row_point (i : Index a j) (X Y : Patch) (u : Lattice) :
    let t := (indices a j).get i
    let s := 2^t.level
    let w := t.root+u
    hex u ≤ 4*s → w ∈ strips (a.R j) (n+1) both →
    (s:ℝ)^6 * chi (coord (a.R j) (n+1) both w) * ‖X w-Y w‖^2 ≤ stripRow a j n both i X Y := by
  intro t s w hu hw
  have active : rad (t.root-w) ≤ 5*s := by
    have bound : rad u ≤ 4*s := (le_max_left _ _).trans hu
    rw [show t.root-w = -u by unfold w; abel]
    simp only [rad, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg] at bound ⊢
    omega
  have weight : middleWeight a j w i * middleScale a j i = (s:ℝ)^6 := by
    change (if rad (t.root-w) ≤ 5*s then ((s:ℝ)^4)⁻¹ else 0) * ((2:ℝ)^t.level)^10 = _
    rw [ite_eq_left active, show (2:ℝ)^t.level = (s:ℝ) by simp [s]]
    have pos : 0 < (s:ℝ) := by unfold s; positivity
    field_simp
  rw [← weight]
  exact Finset.single_le_sum (row_term_nonneg i X Y) hw

theorem row_error {b β B W s e d z r t y : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (big : 1 ≤ b^2*β) (hB : 1 ≤ B)
    (hw : 0 < W) (hs : 1 ≤ s) (he : 0 ≤ e) (hr : 0 < r) (ht : 0 ≤ t)
    (bound : e ≤ 16*(|d| * z)/(b*√β*√s)) (profile : |d|^2 ≤ B*r*t*(4*s/W)^2)
    (row : s^6*t*z^2 ≤ y) : e^2/r ≤ 4096*B/W^2*y := by
  have sp := zero_lt_one.trans_le hs
  have bp := zero_lt_one.trans_le hB
  have sq := pow_le_pow_left₀ he bound 2
  rw [div_pow, mul_pow, mul_pow |d|, mul_pow (b*√β), mul_pow b, Real.sq_sqrt hβ.le,
    Real.sq_sqrt sp.le] at sq
  have step : s*t*z^2 ≤ y :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hs (by decide : (6:ℕ) ≠ 0)) ht) (sq_nonneg z)).trans row
  calc
    _ ≤ 16^2*(B*r*t*(4*s/W)^2*z^2)/(b^2*β*s)/r := by
      refine div_le_div_of_nonneg_right (sq.trans ?_) hr.le
      gcongr
    _ = 4096*B/W^2*(s*t*z^2)/(b^2*β) := by field_simp; ring
    _ ≤ 4096*B/W^2*(s*t*z^2) := div_le_self (by positivity) big
    _ ≤ _ := mul_le_mul_of_nonneg_left step (by positivity)

end Orient.Swap.Str
