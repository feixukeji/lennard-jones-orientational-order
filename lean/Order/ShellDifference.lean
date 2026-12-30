import Order.SiteSeries
import Orient.Vib.Gra.Agreement

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete

theorem shell_difference {ι : Type} [Fintype ι] [DecidableEq ι] {I : Finset ι}
    (X Y R : ↥I → ℝ) {a b K L W H M : ℝ}
    (hk : 0 ≤ K) (hw : 0 ≤ W) (pay : ∑ i, (R i)^2 ≤ L)
    (cost : ∀ i, |X i - a - Y i| ≤ K*(R i)^2)
    (paths : |(∑ i, Y i) - b| ≤ H) (mass : |a| ≤ W) (missing : (Iᶜ.card:ℝ) ≤ M) :
    |(∑ i, X i) - (Fintype.card ι * a + b)| ≤ K*L + H + M*W := by
  have err : |∑ i, (X i - a - Y i)| ≤ K*L := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => cost i).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left pay hk
  have loss : |(Iᶜ.card : ℝ) * a| ≤ M*W := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right missing hw)
  have split : (∑ i, X i) - (Fintype.card ι * a + b) =
      (∑ i, (X i - a - Y i)) + ((∑ i, Y i) - b) - (Iᶜ.card : ℝ)*a := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul, ← card_add_card_compl I, Nat.cast_add]
    ring
  rw [split]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add err paths)) loss)

theorem sum_shell_difference {X Y Z : ℕ → ℝ} {a b c N l s E : ℝ}
    (hx : HasSum X a) (hy : HasSum Y b) (hz : HasSum Z c) (he : 0 ≤ E)
    (diff : ∀ k, |X k - (N*Y k + l/6*Z k*s)| ≤ E*(1/2:ℝ)^k) :
    |a-(N*b + l/6*c*s)| ≤ 2*E := by
  have series := hx.sub ((hy.mul_left N).add ((hz.mul_left (l/6)).mul_right s))
  have major := hasSum_geometric_two.mul_left |E|
  rw [abs_of_nonneg he, mul_comm E 2] at major
  rw [← Real.norm_eq_abs]
  exact series.norm_le_of_bounded major fun k => by rw [Real.norm_eq_abs]; exact diff k

end Orient.Vib
