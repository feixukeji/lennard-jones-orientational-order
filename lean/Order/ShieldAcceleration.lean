import Order.ScaledSupport

noncomputable section
open LJ Real Finset Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem moving_charge {B η τ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a : Params} {x : ℝ}, Margin a x → a.η = η → a.pairTol = τ →
      ∀ (k : ℕ) (q v : Patch) (h Z : ℝ), let V := offsets (B*2^k)
      0 < Z → |h| ≤ Z → (∀ i ∈ insert 0 V, ‖(v-(h/x) • q) i‖ ≤ √a.β*Z) →
      ∃ d e, Line (fun t : ℝ => shield a V (triPoint (x+t*h)) (q+t • v)) d e ∧
        |shield a V (triPoint x) q| ≤ 1 ∧
        |d| * (1/16:ℝ)^k ≤ K*(3/32:ℝ)^k*Z ∧
        |e| * (1/16:ℝ)^k ≤ K*(3/32:ℝ)^k*Z^2 := by
  obtain ⟨K,hK,charge⟩ := shield_rate hb he ht (by norm_num : (4:ℝ)/63 ≤ 3/32)
  have enlarge : K ≤ K*(1+2/η) :=
    le_mul_of_one_le_right (zero_le_one.trans hK) (le_add_of_nonneg_right (by positivity))
  refine ⟨K*(1+2/η),hK.trans enlarge,?_⟩
  intro a x m eta tol k q v h Z V hz hh bound
  have low : η ≤ x := by linarith only [eta,m.eta,m.gap]
  have hx := he.trans_le low
  have hp := sqrt_pos.mpr m.beta
  obtain ⟨d,e,line,val,first,second⟩ :=
    charge m eta tol k q (v-(h/x) • q) (√a.β*Z) (mul_pos hp hz) bound
  rw [inv_mul_cancel_left₀ hp.ne'] at first second
  refine ⟨d,e-2*(h/x)*d,(line.clock (h/x)).congr (moving_shield hx V q v h),val,?_,?_⟩
  · exact first.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right enlarge (by positivity)) hz.le)
  have speed : |2*(h/x)| ≤ 2/η*Z := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_div,abs_of_pos hx]
    have t := (div_le_div_of_nonneg_right hh hx.le).trans
      (div_le_div_of_nonneg_left hz.le he low)
    exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : (0:ℝ) ≤ (1/16:ℝ)^k)).trans ?_
  rw [add_mul,abs_mul (2*(h/x)),mul_assoc |2*(h/x)|]
  refine (add_le_add second (mul_le_mul speed first (by positivity) (by positivity))).trans_eq ?_
  ring

end Orient.Vib.Mod
