import Order.SeamMasks

noncomputable section
open LJ LJ.Local Filter Real
namespace Orient.Swap.End
open Concrete

theorem seam_scale (w : Window) :
    ∀ᶠ a in table w, a.τ ≤ 1/1000 ∧ ∀ j,
      2*a.η ≤ width a j ∧
      (∀ k ≤ a.topBit j, 40*(2^k:ℕ)*K₀ a ≤ width a j) ∧
      (∀ i < j, 4*reach a i ≤ width a j) := by
  have large : ∀ᶠ a in table w, a.τ ≤ 1/1000 ∧ 0 < a.η ∧
      1280*K₀ a/a.η ≤ a.B ∧ 20 ≤ a.β ∧ (400*K₀ a/a.η)^4 ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    intro L _ Ct _ ct _
    let K := 30*(1+Gen.spacing w.m w.n)
    filter_upwards [knobs_large (by decide : 7 < 26) 1000,
      knobs_large (by decide : 14 < 26) (1280*K/η)] with h ht hb
    filter_upwards [eventually_ge_atTop (20:ℝ),eventually_ge_atTop ((400*K/η)^4)]
      with β hβ big
    intro t _
    refine ⟨?_,hη,hb.le.trans (Nat.le_ceil _),hβ,big⟩
    rw [one_div]
    exact inv_anti₀ (by norm_num) ht.le
  filter_upwards [large] with a ha
  obtain ⟨ht,hη,hb,hβ,big⟩ := ha
  have hk₀ := zero_lt_one.trans_le (K_large a)
  have base : 0 < a.B := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hb)
  refine ⟨ht,fun j => ?_⟩
  have grow : a.β ≤ (a.R j:ℝ) :=
    (le_self_pow₀ (by linarith only [hβ] : 1 ≤ a.β) (by decide : (2:ℕ) ≠ 0)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos base j))))
  refine ⟨?_,?_,?_⟩
  · unfold width
    linarith only [mul_le_mul_of_nonneg_left (hβ.trans grow) hη.le]
  · intro k hk
    have hr : 1 ≤ (a.R j:ℝ) := by linarith only [hβ,grow]
    have factor : 400*K₀ a/a.η ≤ (a.R j:ℝ)^(1/4:ℝ) := by
      have u := Real.rpow_le_rpow (by positivity) (big.trans grow) (by norm_num : (0:ℝ) ≤ 1/4)
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 400*K₀ a/a.η)] at u
      norm_num at u
      exact u
    have one : 1 ≤ (a.R j:ℝ)^(3/4:ℝ) := Real.one_le_rpow hr (by norm_num)
    have bit : 2^k ≤ ⌊(a.R j:ℝ)^(3/4:ℝ)⌋₊ :=
      (Nat.pow_le_pow_right (by decide) hk).trans
        (Nat.pow_log_le_self _ (Nat.floor_pos.mpr one).ne')
    have upper : (2:ℝ)^k ≤ (a.R j:ℝ)^(3/4:ℝ) :=
      le_trans (by exact_mod_cast bit) (Nat.floor_le (zero_le_one.trans one))
    have prod := mul_le_mul ((div_le_iff₀' hη).mp factor) upper (by positivity) (by positivity)
    rw [mul_assoc a.η,← Real.rpow_add (zero_lt_one.trans_le hr),
      show (1/4:ℝ)+3/4 = 1 by norm_num,Real.rpow_one] at prod
    unfold width
    push_cast
    linarith only [prod]
  · intro i hij
    have step : a.R i*a.B ≤ a.R j := by
      unfold Params.R
      rw [mul_assoc,← pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right base hij)
    have bound : (a.R i:ℝ)*a.B ≤ a.R j := by exact_mod_cast step
    unfold reach width
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀' hη).mp hb)
      (Nat.cast_nonneg (α := ℝ) (a.R i)),mul_le_mul_of_nonneg_left bound hη.le]

end Orient.Swap.End
