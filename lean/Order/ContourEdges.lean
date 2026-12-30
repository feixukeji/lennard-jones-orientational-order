import Order.GridBoundary
import Orient.Rec.Fibre.Hex

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Swap.Str

private lemma square_rad {l : ℝ} (hl : 0 < l) (z : Lattice) :
    l*rad z ≤ ‖squareSite l z‖ := by
  have coord (m : ℤ) : l*(m.natAbs:ℝ) = |l*(m:ℝ)| := by
    rw [abs_mul,abs_of_pos hl,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [rad,Nat.cast_max,mul_max_of_nonneg _ _ hl.le,coord,coord]
  exact max_le (PiLp.norm_apply_le (squareSite l z) 0) (PiLp.norm_apply_le (squareSite l z) 1)

theorem contour_edges {R : ℕ} {l : ℝ} {d : Patch}
    (hr : 4 ≤ R) (hl : 0 < l)
    (pos : ∀ u ∈ extend (patch R true), ‖d u‖ ≤ l*R/10000)
    (step : ∀ v : Lattice, 4*R ≤ rad v → rad v ≤ 6*R → ∀ k : Fin 6,
      ‖d (v+eu k)-d v‖ ≤ l/1000)
    {v u : Lattice} (hv : v ∈ Concrete.boundary (5*R))
    (hu : u ∈ extend (patch R true)) :
    ‖d v-d u‖ ≤ 0.05*‖squareSite l (v-u)‖ := by
  have edge := Swap.boundary_iff.mp hv
  have grid := square_rad hl (v-u)
  by_cases far : R ≤ 4*rad (v-u)
  · have mem : v ∈ extend (patch R true) :=
      Swap.in_extended (Swap.in_patch (by omega) (by omega))
    have size : (R:ℝ) ≤ 4*(rad (v-u):ℝ) := by exact_mod_cast far
    have rp : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [norm_sub_le (d v) (d u),pos v mem,pos u hu,grid,
      mul_le_mul_of_nonneg_left size hl.le,mul_pos hl rp]
  have inside (z : Lattice) (hz : 2*rad z ≤ R) :
      4*R ≤ rad (v-z) ∧ rad (v-z) ≤ 6*R := by
    simp only [rad,Prod.fst_sub,Prod.snd_sub] at hz edge ⊢
    omega
  have walk (n : ℕ) (hn : 2*n ≤ R) (z : Lattice) (hz : hex z ≤ n) :
      ‖d v-d (v-z)‖ ≤ (n:ℝ)*(l/1000) := by
    induction n generalizing z with
    | zero =>
      rw [Fibre.hex_zero (Nat.eq_zero_of_le_zero hz)]
      simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      rcases hz.eq_or_lt with eq|lt
      · obtain ⟨w,hw,k,ez⟩ := Fibre.predecessor eq
        have short : rad z ≤ n+1 := (le_max_left _ _).trans hz
        obtain ⟨lo,hi⟩ := inside z (by omega)
        have last := step (v-z) lo hi k
        rw [show v-z+eu k = v-w by rw [ez]; abel] at last
        exact (norm_sub_le_norm_sub_add_norm_sub _ (d (v-w)) _).trans
          (add_le_add (ih (by omega) w (Fibre.in_ball.mp hw)) last)
      exact (ih (by omega) z (Nat.le_of_lt_succ lt)).trans (le_add_of_nonneg_right (by positivity))
  have path := walk (2*rad (v-u)) (by omega) (v-u) (by unfold hex rad; omega)
  rw [sub_sub_cancel,Nat.cast_mul,Nat.cast_ofNat] at path
  linarith only [path,grid,norm_nonneg (squareSite l (v-u))]

end Orient.Rec
