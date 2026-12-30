import SunHu.Channel

/-! §3. The integer widths of the interpolation strips and the room
left by the two families of three-layer enlargements. -/
open Finset Real Filter Topology
noncomputable section
namespace SunHu.Strips

def width (R : ℝ) (l : ℕ) := ⌊R/(20*(1+(l:ℝ))^2)⌋₊
def height (R : ℝ) (N : ℝ) (l : ℕ) := ⌊(width R l:ℝ)/(N*(1+(l:ℝ))^2)⌋₊

theorem extent {R : ℝ} (hr : 0 < R) (N : ℕ) :
    3 * (∑ i ∈ range N, (width R (i+1):ℝ)) < R/10 := by
  let v := fun i : ℕ => R/(20*((i:ℝ)+3/2))
  have k (i : ℕ) (_ : i ∈ range N) : (width R (i+1):ℝ) ≤ v i - v (i+1) := by
    apply (Nat.floor_le (by positivity : 0 ≤ R/(20*(1+((i+1:ℕ):ℝ))^2))).trans
    unfold v
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith
  have h := sum_le_sum k
  rw [sum_range_sub'] at h
  have e : v 0 = R/30 := by unfold v; norm_num
  have p : 0 < v N := by unfold v; positivity
  linarith

theorem levels :
    ∀ᶠ R : ℝ in atTop, ∀ l ≤ length R, 1+(l:ℝ) ≤ R^((1:ℝ)/64) := by
  have p : 0 < log 2 := log_pos (by norm_num)
  have a := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).bound
    (show 0 < log 2 / 24 by positivity)
  filter_upwards [a,eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).eventually
      (eventually_ge_atTop 26)] with R small hr big l hl
  have t := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hr) p.le)
  have u : (l:ℝ) ≤ ↑(length R) := by exact_mod_cast hl
  rw [length,Nat.cast_mul,Nat.cast_ofNat] at u
  change ‖log R‖ ≤ log 2/24 * ‖R^((1:ℝ)/64)‖ at small
  have pos : 0 < R := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hr),
    abs_of_pos (by positivity)] at small
  have h : log R / log 2 ≤ R^((1:ℝ)/64)/24 :=
    (div_le_iff₀ p).mpr (by linarith)
  change 26 ≤ R^((1:ℝ)/64) at big
  linarith

theorem widths (N : ℝ) (p : 1 ≤ N) :
    ∀ᶠ R : ℝ in atTop, ∀ l ≤ length R, 10*R^((7:ℝ)/8) < (width R l:ℝ) ∧
      10*R^((7:ℝ)/8) < (height R N l:ℝ) := by
  filter_upwards [levels, eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
      (eventually_ge_atTop (300*N))] with R h r k l hl
  have rp := zero_lt_one.trans_le r
  have t : (1+(l:ℝ))^4 ≤ R^((1:ℝ)/16) := by
    have a := pow_le_pow_left₀ (by positivity) (h l hl) 4
    rw [←Real.rpow_mul_natCast rp.le] at a
    norm_num at a
    exact a
  let x := R^((7:ℝ)/8)
  have g : 1 ≤ x := one_le_rpow r (by norm_num)
  change 300*N ≤ R^((1:ℝ)/16) at k
  let y := 1+(l:ℝ)
  have v : 1 ≤ y := by unfold y; simp
  have z : 1 ≤ N*y^2 := one_le_mul_of_one_le_of_one_le p (one_le_pow₀ v)
  have m : 300*N*y^4*x ≤ R := by
    have u := mul_le_mul k t (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_right u (by linarith : 0 ≤ x)).trans
    unfold x
    rw [←rpow_add rp,←rpow_add rp]
    norm_num
  have s : 15*N*y^2*x ≤ R/(20*y^2) := by
    rw [le_div_iff₀ (by have a : 0 < y := (by linarith); positivity)]
    linarith
  have b : R/(20*y^2) < (width R l:ℝ)+1 := Nat.lt_floor_add_one _
  have w : 13*N*y^2*x < (width R l:ℝ) := by
    linarith [one_le_mul_of_one_le_of_one_le z g]
  have d : 13*x < (width R l:ℝ)/(N*y^2) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have e : (width R l:ℝ)/(N*y^2) < (height R N l:ℝ)+1 := Nat.lt_floor_add_one _
  change 10*x < _ ∧ 10*x < _
  constructor <;> linarith [le_mul_of_one_le_left (zero_le_one.trans g) z]

end SunHu.Strips

