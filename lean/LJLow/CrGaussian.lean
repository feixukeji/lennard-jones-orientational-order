import LJLow.Harm

/-!
# A uniform Gaussian bound for the residual Fourier energy

A pointwise error estimate for the smooth square root gives a Gaussian
majorant for the weighted remainder. Its Fourier transform is summable
on the lattice, uniformly on finite restrictions.
-/

open MeasureTheory Set Filter Topology
open scoped Real ContDiff FourierTransform
namespace LJ.Low
open LJ

namespace Ker

noncomputable def gauss {c : ℝ} (hc : 0 < c) : Ker where
  k z := Real.exp (-c * ‖z‖ ^ 2)
  cont := by fun_prop
  rad := fun _ _ h => by rw [h]
  C := 1
  c := c
  c_pos := hc
  bound := fun _ => by rw [abs_of_pos (Real.exp_pos _),one_mul]

lemma gauss_F {c : ℝ} (hc : 0 < c) (x : Plane) :
    (gauss hc).F x = π/c * Real.exp (-(π ^ 2 / c) * ‖x‖ ^ 2) := by
  have h := fourier_gaussian_real hc x
  apply Complex.ofReal_injective
  rw [← F_fourier]
  rw [show -(π ^ 2 / c) * ‖x‖ ^ 2 = -(π ^ 2 * ‖x‖ ^ 2) / c by ring,Complex.ofReal_mul]
  exact h

lemma gaussian_row_bound {ℓ c : ℝ} (hl : 0 < ℓ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset Site, ∀ z : Plane,
      ∑ p : A, |(gauss hc).F (z - triPoint ℓ p.1)| ≤ C := by
  obtain ⟨D,hD,h⟩ := SPair.exp_le_dcy (show 0 < π^2 / c by positivity) 3
  obtain ⟨K,hK,hb⟩ := exists_dcy_bound hl (show (2:ℝ)<3 by norm_num)
  refine ⟨π/c * D * K,by positivity,fun A z => ?_⟩
  have hs : ∑ p : A, dcy 3 (z - triPoint ℓ p.1) ≤ K := by
    rw [Finset.sum_coe_sort A (fun p => dcy 3 (z - triPoint ℓ p))]
    exact ((summable_dcy hl (by norm_num : (2:ℝ)<3) z).sum_le_tsum A
      (fun _ _ => (dcy_pos _ _).le)).trans (hb z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show 0 ≤ π/c * D by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [gauss_F,abs_of_pos (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

lemma gaussian_gram {ℓ c : ℝ} (hl : 0 < ℓ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset Site) (a : A → ℝ),
    ∫ ξ, (gauss hc).k ξ * sf a (fun p : A => triPoint ℓ p.1) ξ ≤ C * ∑ p, a p ^ 2 := by
  obtain ⟨C,hc0,h⟩ := gaussian_row_bound hl hc
  refine ⟨C,hc0,fun A a => ?_⟩
  rw [← quad_eq]
  let b := fun p q : A => |(gauss hc).F (triPoint ℓ p.1 - triPoint ℓ q.1)|
  let u := fun p q => a p ^ 2 * b p q
  have h1 : ∑ p, ∑ q, u p q ≤ C * ∑ p, a p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    unfold u
    rw [← Finset.mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (h A _) (sq_nonneg _)
  have h2 : ∀ p q : A, a p * a q * (gauss hc).F (triPoint ℓ p.1 - triPoint ℓ q.1) ≤
      (u p q + u q p) / 2 := by
    intro p q
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have hb : b q p = b p q := by unfold b; rw [(gauss hc).F_sub_comm]
    unfold u
    rw [hb]
    have h3 : |a p| * |a q| ≤ (a p^2 + a q^2)/2 := by
      nlinarith [sq_nonneg (|a p| - |a q|),sq_abs (a p),sq_abs (a q)]
    exact (mul_le_mul_of_nonneg_right h3 (show 0 ≤ b p q from abs_nonneg _)).trans_eq (by ring)
  refine (Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => h2 p q))).trans ?_
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  have e : ∑ p, ∑ q, u q p = ∑ p, ∑ q, u p q := Finset.sum_comm
  rw [e]; linarith

/-- A single majorant that works at every approximation accuracy. -/
lemma root_envelope (K : Ker) :
    ∃ (C c : ℝ) (_ : 0 < c), 0 ≤ C ∧ ∀ ξ : Plane,
      K.k ξ + √(K.k ξ) * ‖ξ‖ ^ 2 ≤ C * Real.exp (-c * ‖ξ‖ ^ 2) := by
  have hc := K.c_pos
  have hC := K.C_nonneg
  obtain ⟨D,hD,h⟩ := exp_le_decay (show 0 < K.c/4 by positivity) 1
  refine ⟨K.C + √K.C * D, K.c/4, by positivity, by positivity, fun ξ => ?_⟩
  let t := ‖ξ‖ ^ 2
  let w := Real.exp (-(K.c/4)*t)
  have ht : 0 ≤ t := sq_nonneg _
  have hw : 0 < w := Real.exp_pos _
  have h1 : K.k ξ ≤ K.C * w := by
    refine (le_abs_self _).trans ((K.bound _).trans (mul_le_mul_of_nonneg_left ?_ hC))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  have h2 : √(K.k ξ) ≤ √K.C * (w*w) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (le_abs_self _).trans ((K.bound _).trans_eq ?_)⟩
    rw [mul_pow,Real.sq_sqrt hC]
    unfold w t
    rw [← Real.exp_add,← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have h3 : w*t ≤ D := by
    have hu := h t ht
    rw [pow_one, le_div_iff₀ (by positivity)] at hu
    change w * (1+t) ≤ D at hu
    linarith
  rw [add_mul]
  refine add_le_add h1 ((mul_le_mul_of_nonneg_right h2 ht).trans ?_)
  change √K.C * (w*w) * t ≤ √K.C * D * w
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ √K.C * w by positivity)]

end Ker
end LJ.Low
