import Orient.Vib.Mod.Grid
import Orient.Swap.Loc.Separation
import LJ.Gen.Rep

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def decayKernel (v : Lattice) := ((1+‖Vib.pt v‖)^6)⁻¹

theorem kernel_moment :
    Summable (fun v : Lattice => (1+‖Vib.pt v‖)^3*decayKernel v) := by
  refine (Low.summable_dcy_zero (ℓ := 1) one_pos (r := (3 : ℕ)) (by norm_num)).congr fun v => ?_
  rw [Low.dcy, Real.rpow_neg (by positivity), Real.rpow_natCast, decayKernel, Vib.pt]
  field_simp

theorem crystal_step {ι : Type} (A : Vib.Crystal ι) (v : Lattice) :
    A.grad v ≤ 4*(1+‖Vib.pt v‖)^2 * A.nearest := by
  have path : A.grad v ≤ (hex v:ℝ)^2 * A.nearest := by
    generalize len : hex v = n
    induction n generalizing v with
    | zero =>
      have zero : v = 0 := by
        simp only [hex, rad] at len
        exact Prod.ext (by change v.1 = 0; omega) (by change v.2 = 0; omega)
      simp [zero, Vib.Crystal.grad, Vib.Crystal.diff, A.zero]
    | succ n ih =>
      by_cases hn : n = 0
      · subst n
        obtain ⟨i, rfl⟩ := Rigid.hex_one.mp len
        simpa using Vib.Mod.nearest_spoke A i
      have pos : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      obtain ⟨i, hi⟩ := hd_step (p := v) (m := n) (by rwa [← hex_hd])
      rw [← hex_hd] at hi
      have prev : hex (v-eu i) = n := by
        have edge := hex_edge (le_refl (hex (v-eu i))) i
        rw [sub_add_cancel, len] at edge
        omega
      have step := A.path_add (v-eu i) (eu i) n
      rw [sub_add_cancel] at step
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_left _ pos
      linarith only [step, mul_le_mul_of_nonneg_left (ih _ prev)
        (by positivity : 0 ≤ (n:ℝ)+1), mul_le_mul_of_nonneg_left (Vib.Mod.nearest_spoke A i)
        (by positivity : 0 ≤ (n:ℝ)*(n+1))]
  have size : (hex v:ℝ) ≤ 2*(1+‖Vib.pt v‖) := by
    unfold Vib.pt
    linarith only [hex_lower one_pos v, norm_nonneg (triPoint 1 v)]
  refine path.trans (mul_le_mul_of_nonneg_right ?_ (A.orbit_nn Vib.e))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2).trans_eq (by ring)

end Orient.Swap.Str
