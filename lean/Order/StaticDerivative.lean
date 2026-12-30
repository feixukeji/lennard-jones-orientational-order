import Order.PhiLine
import Orient.Vib.Gra.Coefficient

/-! Total variation of the vector coefficients on a full offset list.
The direction simultaneously maximizes the linear terms at every slot. -/
noncomputable section
open LJ hiding phi
open Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib
open Concrete

theorem coefficient_mass {η B : ℝ} (he : 0 < η) (hb : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ {L δ : ℝ} {U : Correction}, Regular η L U →
      PlaneNorm η U δ → 0 ≤ δ → ∀ (l : ℝ), η < l → ∀ k : ℕ,
      let V := offsets (B*2^k)
      (∑ i ∈ V, ‖staticCoeff U l k V i‖) ≤ C*δ*(1/16:ℝ)^k := by
  obtain ⟨C,hC,line⟩ := Mod.phi_line he hb
  refine ⟨C,hC,?_⟩
  intro L δ U reg norm hd l hl k V
  let c := staticCoeff U l k V
  let v : Patch := fun i => if i ∈ V then ‖c i‖⁻¹ • c i else 0
  have ne : 0 ∉ V := by simp [V,offsets_iff]
  have speed (i) (hi : i ∈ V) : ‖v i‖ ≤ 1 := by
    rw [show v i = _ from ite_eq_left hi,norm_smul,Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne (c i) 0 with z|z
    · simp [z]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]
  have align (i) (hi : i ∈ V) : ‖c i‖ = ⟪c i,v i⟫ := by
    rw [show v i = _ from ite_eq_left hi,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rcases eq_or_ne (c i) 0 with z|z
    · simp [z]
    rw [pow_two,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr z)]
  obtain ⟨d,e,jet,_,b,_⟩ := line reg norm hd k (triPoint l) v 1
    (triPoint_zero _) (by simp [v,ne]) (tri_apart hl _) zero_le_one speed
  rw [mul_one] at b
  refine (sum_congr rfl align).trans_le ?_
  rw [static_total reg he.le hl ne k v]
  have value : staticDerivative U l k V v = d := jet.first.deriv
  rw [value]
  exact (le_abs_self _).trans b

end Orient.Vib
