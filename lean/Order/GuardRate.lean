import Order.MovingCap
import Order.ShieldGrowth

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

lemma guard_growth {B K : ℝ} (hb : 0 ≤ B) (hk : 1 ≤ K) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ∀ D : ℝ, 0 < D →
      let H := K*(1+log (shieldSize (offsets (B*2^k))))^m * D
      2*exp 1*H * (1/16:ℝ)^k ≤ A*(4/63:ℝ)^k*D ∧
      8*exp 1*H^2 * (1/16:ℝ)^k ≤ A*(4/63:ℝ)^k*D^2 := by
  obtain ⟨C,_,first⟩ := log_absorb m hb
  obtain ⟨E,_,second⟩ := log_absorb (m*2) hb
  let A := max 1 (max (2*exp 1*K*C) (8*exp 1*K^2*E))
  refine ⟨A,le_max_left ..,?_⟩
  intro k D hd H
  have kp := zero_lt_one.trans_le hk
  have absorb {r s y x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
      (growth : y*(1/16:ℝ)^k ≤ s*(4/63:ℝ)^k) (cost : r*s ≤ A) :
      r*y*x*(1/16:ℝ)^k ≤ A*(4/63:ℝ)^k*x := by
    rw [mul_right_comm,mul_assoc r y]
    apply mul_le_mul_of_nonneg_right _ hx
    refine (mul_le_mul_of_nonneg_left growth hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cost (by positivity)
  constructor
  · refine le_of_eq_of_le ?_ (absorb (by positivity : 0 ≤ 2*exp 1*K) hd.le (first k)
      ((le_max_left _ _).trans (le_max_right _ _)))
    unfold H shieldSize
    ring
  refine le_of_eq_of_le ?_ (absorb (by positivity : 0 ≤ 8*exp 1*K^2) (sq_nonneg D) (second k)
    ((le_max_right _ _).trans (le_max_right _ _)))
  unfold H shieldSize
  rw [pow_mul]
  ring

end Orient.Vib.Mod
