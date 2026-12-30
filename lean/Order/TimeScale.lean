import Order.CollarGap

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Block
open Cpl

theorem scale_choice {B : ℝ} (hb : 1 ≤ B) :
    ∀ᶠ M : ℕ in atTop, ∃ p : ℕ, 12 ≤ p ∧ (M:ℝ)^2 ≤ growth^p ∧
      margin M 0 = 0 ∧ (∀ j, 2*margin M j ≤ patchSize M) ∧
      ∀ j < p, let a := margin M j
        let b := margin M (j+1)
         ∃ r : ℝ, 1 ≤ r ∧ 8*B*r ≤ (M:ℝ) ∧
          (M:ℝ) ≤ (16384*B)*2^j*r ∧ a < b ∧
          16*B*r ≤ (b:ℝ)-a ∧ 2/((b:ℝ)-a) ≤ 2048*2^j/M := by
  filter_upwards [eventually_ge_atTop (16^12 : ℕ), eventually_ge_atTop ⌈(16384*B)^2⌉₊]
    with M hm large
  have size : (16384*B)^2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr large)
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have bp := zero_lt_one.trans_le hb
  have depth : 12 ≤ Nat.log 16 M := Nat.le_log_of_pow_le (by decide) hm
  obtain ⟨p, hp, many, growth, zero, half, steps⟩ := collar_scales (M := M) (by omega)
  rw [max_eq_right depth] at hp
  have bounds := scale_bounds (M := M) (by omega)
  refine ⟨p, many, growth, zero, half, ?_⟩
  intro j hj a b
  have level : j ≤ rootLevel M := by unfold rootLevel; omega
  have power : ((2 : ℝ)^j)^2 ≤ M :=
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide : 2 ≤ 4)).trans
      (bounds.2.2 j level).1
  have room : 16384*B*(2 : ℝ)^j ≤ M := by
    linarith only [size, power, sq_nonneg (16384*B - (2 : ℝ)^j)]
  have ab : a < b := (steps j hj).1
  have gap : (M : ℝ) ≤ 1024*2^j*((b : ℝ)-a) := (steps j hj).2
  have lower : 16*B ≤ (b : ℝ)-a := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (1024 : ℝ)*2^j)
    linarith only [room, gap]
  let r := ((b : ℝ)-a)/(16*B)
  have scale : 16*B*r = (b : ℝ)-a := mul_div_cancel₀ _ (by positivity)
  refine ⟨r, ?_, ?_, ?_, ab, scale.le, ?_⟩
  · exact (le_div_iff₀ (by positivity : 0 < 16*B)).mpr (by rwa [one_mul])
  · have hb' : 2*b ≤ patchSize M := half (j+1)
    have bound : (b : ℝ) ≤ M := by exact_mod_cast (show b ≤ M by have := bounds.1; omega)
    linarith only [scale, bound, Nat.cast_nonneg (α := ℝ) a, mp]
  · rw [← scale] at gap
    linarith only [gap]
  · rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) lower) mp]
    linarith only [gap]

end Orient.Vib.Block
