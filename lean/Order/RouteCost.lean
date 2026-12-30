import Order.PairedLists
import Order.StaticDerivative

noncomputable section
open LJ hiding phi
open LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib
open Concrete

theorem path_charge {b : Record} {p : Period} {y : b.Space} {l T Q E κ : ℝ}
    {f : Fans b p y l} (g : MovingFrame f)
    (hl : 0 < l) (ht : 1 ≤ T) (he : 0 ≤ E) (hq : 0 ≤ Q)
    (energy : ∀ v, (g.path v).energy ≤ E)
    (I : Finset Lattice) (v : Lattice → Route b)
    (weights : ∑ z ∈ I, ‖(v z).coeff‖ ≤ κ)
    (len : ∀ z ∈ I, ((v z).n:ℝ) ≤ 2*T)
    («omit» : ∀ z ∈ I, ((v z).omitPos.card:ℝ) ≤ Q*T^2 ∧ ((v z).omitNeg.card:ℝ) ≤ Q*T^2) :
    |(∑ z ∈ I, g.effect (v z)) - l/6*(∑ z ∈ I, MovingFrame.dilation (v z))*
      radialTotal f g.angle| ≤ 32*l*κ*T^3*(E+Q) := by
  have tp := zero_lt_one.trans_le ht
  have single (z : Lattice) (hz : z ∈ I) (s : Finset (Spoke b)) (hs : (s.card : ℝ) ≤ Q*T^2) :
      (g.path (v z)).charge s ≤ (104*E + 3*Q)*T^3 := by
    have n : ((g.path (v z)).n : ℝ) ≤ 2*T := len z hz
    have size : 1 + ((g.path (v z)).n : ℝ) ≤ 3*T := by linarith only [ht, n]
    have en := energy (v z)
    have nn := (g.path (v z)).energy_nn
    unfold PathData.charge
    calc
      _ ≤ 10*(2*T)^3*E + (3*T)*(Q*T^2 + 2*(2*T)^2*E) := by gcongr
      _ = (104*E + 3*Q)*T^3 := by ring
  have cost (z : Lattice) (hz : z ∈ I) :
      g.charge (v z) ≤ ‖(v z).coeff‖ * (32*l*T^3*(E+Q)) := by
    have both := add_le_add (single z hz _ («omit» z hz).1) (single z hz _ («omit» z hz).2)
    have total := both.trans (show (104*E + 3*Q)*T^3 + (104*E + 3*Q)*T^3 ≤
        384*(E+Q)*T^3 by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [he, hq]) (by positivity))
    rw [MovingFrame.charge, abs_of_pos (by positivity : 0 < l/12)]
    exact (mul_le_mul_of_nonneg_left total (by positivity)).trans_eq (by ring)
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z hz =>
    (g.effect_bound (v z)).trans (cost z hz)).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right weights (by positivity)).trans_eq (by ring)

end Orient.Vib
