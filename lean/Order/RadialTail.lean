import Order.DefectGraph
import LJLocal.HardLat

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned
open Concrete

theorem route_tail {B ε : ℝ} (hb : 0 < B) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ V : Finset Lattice, (∀ v ∈ V, R < ‖pt v‖) →
      (∑ v ∈ V, B / ‖pt v‖^8 * (hex v:ℝ)^2) ≤ ε := by
  let F (v : Lattice) := (‖pt v‖^4)⁻¹
  have term (p : NZ) : F p.1 = ((OAI.SharpPlanar.hexNat p.1:ℝ)^2)⁻¹ :=
    zetaA2_term 2 p.1
  obtain ⟨summable,total⟩ := tsum_nz (G := F) (by simp [F,pt,triPoint_zero])
    ((summable_hex_inv_pow (k := 2) le_rfl).congr fun p => (term p).symm)
  have bound : ∑' v, F v ≤ 100 := by
    rw [total,tsum_congr term]
    exact hex_sq_sum
  refine ⟨max 1 (√(144*B/ε)),le_max_left _ _,?_⟩
  intro V far
  have mass : ∑ v ∈ V, F v ≤ 100 :=
    (summable.sum_le_tsum V (fun v _ => by unfold F; positivity)).trans bound
  calc
    _ ≤ ∑ v ∈ V, ε/100 * F v := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨one,large⟩ := max_lt_iff.mp (far v hv)
      have pos := zero_lt_one.trans one
      have size := pow_le_pow_left₀ (Real.sqrt_nonneg _) large.le 2
      rw [Real.sq_sqrt (by positivity),div_le_iff₀ he] at size
      have coeff : B*(6/5)^2 / ‖pt v‖^2 ≤ ε/100 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [size]
      calc
        _ ≤ B / ‖pt v‖^8 * ((6/5)*‖pt v‖)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (route_length v) 2)
            (by positivity)
        _ = B*(6/5)^2 / ‖pt v‖^2 * F v := by unfold F; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right coeff (by unfold F; positivity)
    _ = ε/100 * ∑ v ∈ V, F v := (mul_sum ..).symm
    _ ≤ ε/100 * 100 := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = ε := by ring

end Orient.Vib.Pinned
