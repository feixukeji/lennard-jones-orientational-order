import Order.ItemForce
import Order.ItemColumns
import Order.ForceData

noncomputable section
open LJ Real Finset Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem force_energy {a : Params} {U : Correction} {x L A : ℝ} {M k : ℕ}
    (m : Margin a x) (reg : Regular a.η L U) (ha : 0 ≤ A)
    (i : Sites M) (bound : ∀ u v : Field M, ∃ d ∈ listSites (listRadius a) k,
      |D₂ (item a U x k i) u v v| ≤ A*‖relative i v d‖^2)
    (z : Vec (dim M)) (d : Plane) (hd : ‖d‖ = 1) (R : ℝ) (hr : 0 < R)
    (left : ∀ d ∈ listSites (listRadius a) k, ‖relative i ((pack M).symm z) d‖^2 ≤ R) :
    (∑ j, (siteForce a U x k d i j z)^2) ≤ 16*A^2*R ∧
    ∀ j, ∀ hm : 0 < M, i ∉ roots hm (listRadius a) k j → siteForce a U x k d i j z = 0 := by
  let F := fderiv ℝ (item a U x k i) ((pack M).symm z)
  have estimate (v : Field M) (T : ℝ) (ht : 0 < T)
      (right : ∀ w ∈ listSites (listRadius a) k, ‖relative i v w‖ ≤ T) :
      |F v| ≤ 2*A*√R*T :=
    item_force m reg ha i bound _ v _ T (sqrt_pos.mpr hr) ht
      (fun w hw => Real.le_sqrt_of_sq_le (left w hw)) right
  have op (v : Field M) : |F v| ≤ 4*A*√R*‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hm := (Nat.zero_le _).trans_lt i.1.isLt
    have right (w : Lattice) : ‖relative i v w‖ ≤ 2*‖v‖ := by
      rw [relative, FinVol.reindex hm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
    exact (estimate v (2*‖v‖) (mul_pos two_pos (norm_pos_iff.mpr hv))
      (fun w _ => right w)).trans_eq (by ring)
  constructor
  · refine (columns_bound F (by positivity : 0 ≤ 4*A*√R) op d hd).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hr.le]
    ring
  intro j hm miss
  have cont : Continuous (fun T : ℝ => 2*A*√R*T) := by fun_prop
  have zero : |F (atom j d)| ≤ 2*A*√R*0 := by
    apply ge_of_tendsto (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with T ht
    refine estimate _ T ht fun w hw => ?_
    rw [no_incidence hm miss d w hw, norm_zero]
    exact (show 0 < T from ht).le
  rw [mul_zero] at zero
  exact abs_nonpos_iff.mp zero

end Orient.Vib.Mod
