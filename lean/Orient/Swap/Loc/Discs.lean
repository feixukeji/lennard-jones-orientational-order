import Orient.Swap.Loc.Price

noncomputable section
open Set LJ Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}

lemma disc_price (s : RefillScale a) (n : Numeric a) {m : ℕ} (hm : m ≤ (a.R j)^3) :
    7*(a.R j:ℝ)^13 + Real.log m.factorial -
      m*(2*Real.log (((a.R j:ℝ)^10)⁻¹) + Real.log Real.pi) ≤
        (run a U).refillCost j := by
  let R := (a.R j:ℝ)
  have h : 1 ≤ R := s.one n j
  have hp : 0 < R := zero_lt_one.trans_le h
  have b : 100 ≤ R := (by norm_num : (100:ℝ) ≤ 10^10).trans (s.large.trans (radius_ge n j))
  have hβ : 0 ≤ a.β := by linarith [s.large]
  have e : (m:ℝ) ≤ R^3 := by unfold R; exact_mod_cast hm
  have f : (m.factorial:ℝ) ≤ (R^3)^m := by
    unfold R
    exact_mod_cast (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left hm _)
  have price := Real.log_le_log (by positivity) f
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at price
  have pi := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  have lin : m * Real.log R ≤ R^13 :=
    (mul_le_mul e (Real.log_le_self hp.le) (Real.log_nonneg h) (by positivity)).trans
      ((pow_succ R 3).symm.le.trans (pow_le_pow_right₀ h (by decide)))
  change 7*R^13 + _ - m*(2*Real.log ((R^10)⁻¹) + Real.log Real.pi) ≤
    a.C * (1+a.β+R)^16
  rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat]
  calc
    _ ≤ 30*R^13 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pi]
    _ ≤ R*R^13 := by gcongr; linarith
    _ ≤ (1+a.β+R)^16 := by
      rw [← pow_succ']
      exact (pow_le_pow_right₀ h (by decide : 14 ≤ 16)).trans
        (pow_le_pow_left₀ hp.le (by linarith) _)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) n.big

def DiscGeometry (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  (∃ B, 0 < r.old j p ν B) →
    ∃ (m : ℕ) (x : Fin m → Plane), m ≤ (r.a.R j)^3 ∧
      ∀ y, (∀ i, y i ∈ Metric.ball (x i) (((r.a.R j:ℝ)^10)⁻¹)) →
        RefillTests r j p ν (zeroCloud y)

theorem discs_of_geometry (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hi : (run a U).Input j)
    (prior : (∃ B, 0 < (run a U).old j p ν B) →
      ∀ A, (run a U).refill j p ν A = 1 → Prior (run a U) j p ν A)
    (geo : DiscGeometry (run a U) j p ν) : RefillDiscs (run a U) j p ν := by
  intro old
  let r := run a U
  obtain ⟨m,x,hm,h⟩ := geo old
  have rp := zero_lt_one.trans_le (s.one n j)
  have pd : 0 < ((a.R j:ℝ)^10)⁻¹ := by positivity
  refine ⟨m,x,_,_,pd,disc_price s n hm,?_,fun y hy => ⟨(h y hy).1,
    refill_lower s n v hi old (h y hy) ?_ (prior old _ (h y hy).1)⟩⟩
  · intro i u hu
    let y := Function.update x i u
    have hy : ∀ t, y t ∈ Metric.ball (x t) (((a.R j:ℝ)^10)⁻¹) := by
      intro t
      by_cases e : t = i
      · simpa [e,y] using hu
      rw [show y t = x t from Function.update_of_ne e _ _]
      exact Metric.mem_ball_self pd
    have pos : 0 < weight a r.spacing j p ν (zeroCloud y) false :=
      zero_lt_one.trans_eq (h y hy).1.symm
    obtain ⟨_,good⟩ := completion pos
    exact good.2.2.2.1 (u,∅) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [y]⟩)
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  rfl

end Orient.Swap
