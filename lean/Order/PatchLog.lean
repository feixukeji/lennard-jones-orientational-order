import Order.WedgeAxis

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Wedge
open Concrete

theorem patch_log (P : Patch) {v : Lattice} {N : ℕ} (hv : hex v ≤ N) :
    ‖P v-P 0‖^2 ≤ 32*(1+log (1+3*(N:ℝ)))*patchEnergy P (3*N) := by
  let X (w : Lattice) := ‖P w-P 0‖
  have lip (w z) : |X w-X z| ≤ ‖P w-P z‖ := by
    simpa only [X,sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (P w-P 0) (P z-P 0)
  have direction (k : ℤ) : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ k.natAbs • a = k := by
    by_cases h : 0 ≤ k
    · exact ⟨1,Or.inl rfl,by rw [nsmul_eq_mul,mul_one]; omega⟩
    exact ⟨-1,Or.inr rfl,by rw [nsmul_eq_mul,mul_neg_one]; omega⟩
  rcases v with ⟨i,j⟩
  obtain ⟨a,ha,ea⟩ := direction i
  obtain ⟨b,hb,eb⟩ := direction j
  simp only [hex,rad] at hv
  have first : hex (0:Lattice) + 2*i.natAbs ≤ 3*N := by
    rw [show hex (0:Lattice) = 0 from rfl]
    omega
  have second : hex (i,0) + 2*j.natAbs ≤ 3*N := by
    simp only [hex,rad]
    omega
  have hx := axis_patch P X lip 0 (a,0) (by rcases ha with rfl|rfl <;> simp) first
  have hy := axis_patch P X lip (i,0) (0,b) (by rcases hb with rfl|rfl <;> simp) second
  rw [zero_add,Prod.smul_mk,ea,smul_zero,show X 0 = 0 by simp [X],sub_zero] at hx
  rw [Prod.smul_mk,smul_zero,eb,Prod.mk_add_mk,add_zero,zero_add] at hy
  push_cast at hx hy
  change (X (i,j))^2 ≤ _
  linarith only [hx,hy,sq_nonneg (X (i,j) - 2*X (i,0))]

end Orient.Vib.Wedge
