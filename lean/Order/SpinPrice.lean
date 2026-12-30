import Order.SpinWall

noncomputable section
open LJ Real Filter
namespace Orient.Vib.Pinned.Net
open Concrete

theorem spin_price (w : Window) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in table w, 1 ≤ a.β ∧ ∀ t ≥ 0, ∀ k : ℕ,
      exp (-((c+t/6)*a.b^2/18432)*a.β*2^k) * wallScale a k * ((2:ℝ)^k)^2 ≤
        (spinRate k)^2 := by
  have small : ∀ᶠ a in table w, 0 < a.b ∧ a.b ≤ 1 := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 9 < 26) 1] with f hf
    exact .of_forall fun _ _ _ =>
      ⟨inv_pos.mpr (zero_lt_one.trans hf),inv_le_one_of_one_le₀ hf.le⟩
  filter_upwards [wall_price_table w (by positivity : 0 < c/3),small] with a price size
  obtain ⟨hb,hu⟩ := size
  refine ⟨price.1,fun t ht k => ?_⟩
  let x := -((c/3+t/3/6)*a.b^2/18432)*a.β*2^k
  have bound : exp x * (2:ℝ)^k / a.b^2 ≤ spinRate k :=
    price.2.2 (t/3) (by positivity) k
  have triple : exp (-((c+t/6)*a.b^2/18432)*a.β*2^k) = (exp x)^3 := by
    rw [pow_succ (exp x) 2,pow_two (exp x),← exp_add,← exp_add]
    congr 1
    unfold x
    ring
  have rate : spinRate k ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  calc
    _ = (exp x * (2:ℝ)^k / a.b^2)^3 * a.b^4 := by
      rw [triple,wallScale]
      field_simp
    _ ≤ (exp x * (2:ℝ)^k / a.b^2)^3 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb.le hu)
    _ ≤ (spinRate k)^3 := pow_le_pow_left₀ (by positivity) bound 3
    _ ≤ _ := pow_le_pow_of_le_one (spinRate_pos k).le rate (by decide : 2 ≤ 3)

end Orient.Vib.Pinned.Net
