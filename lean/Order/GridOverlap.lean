import Order.HexMean
import Order.MotionGap

/-! Averages over hexagons determine the rigid motion up to a
scale-independent error. Only two such averages are needed per overlap. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete

variable {v w z : Lattice} {P W : Patch} {n D : ℕ} {θ φ l e : ℝ}

lemma rad_sum (x y : Lattice) : rad (x+y) ≤ rad x + rad y := by
  simp only [rad,Prod.fst_add,Prod.snd_add]
  omega

lemma rad_triangle (x y z : Lattice) : rad (x-z) ≤ rad (x-y) + rad (y-z) := by
  simpa only [sub_add_sub_cancel] using rad_sum (x-y) (y-z)

lemma rad_reverse (x y : Lattice) : rad (x-y) = rad (y-x) := by
  simp only [rad,Prod.fst_sub,Prod.snd_sub]
  omega

lemma rad_dist (x y : Lattice) : rad (x-y) ≤ rad x + rad y := by
  simp only [rad,Prod.fst_sub,Prod.snd_sub]
  omega

lemma hex_prediction (hn : 12 ≤ n) (he : 0 ≤ e)
    (fit : gridEnergy (P-idealMotion 0 θ l) v n ≤ e^2)
    (d : rad (z-v)+n/3 ≤ n) :
    ‖mean (hexDisc z (n/3)) P - rigidAt P v n θ l z‖ ≤ 24*e := by
  have size : n^2 ≤ 16*(hexDisc z (n/3)).card := by
    refine (Nat.pow_le_pow_left (by omega : n ≤ 4*(n/3)) 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left 16 (hex_card ..)
  have h := rigid_mean (by omega) he fit size (hex_sub d)
  have eq (X Y : Patch) (S) : mean S (X-Y) = mean S X - mean S Y := by
    simp only [mean,Pi.sub_apply,sum_sub_distrib,smul_sub]
  rw [eq,rigidAt,hex_rigid] at h
  exact h

lemma overlap_gap (hl : 0 < l) (hn : 12 ≤ n) (he : 0 ≤ e)
    (left : gridEnergy (P-idealMotion 0 θ l) v n ≤ e^2)
    (right : gridEnergy (W-idealMotion 0 φ l) w n ≤ e^2)
    (jump : rad (w-v) ≤ n/4)
    (same : ∀ x ∈ gridBox v n, x ∈ gridBox w n → P x = W x)
    (dist : rad (z-v) ≤ D*n) :
    ‖rigidAt P v n θ l z - rigidAt W w n φ l z‖ ≤ (1+16*D)*(48*e) := by
  have gap (u : Lattice) (h : rad (u-v) ≤ n/3) :
      ‖rigidAt P v n θ l u - rigidAt W w n φ l u‖ ≤ 48*e := by
    have f : rad (u-v)+n/3 ≤ n := by omega
    have g : rad (u-w)+n/3 ≤ n := by
      have d := rad_triangle u v w
      rw [rad_reverse v w] at d
      omega
    have eq : mean (hexDisc u (n/3)) P = mean (hexDisc u (n/3)) W := by
      unfold mean
      exact congrArg _ (sum_congr rfl fun x hx => same x (hex_sub f hx) (hex_sub g hx))
    have a := hex_prediction hn he left f
    have b := hex_prediction hn he right g
    rw [norm_sub_rev,eq] at a
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add a b).trans_eq (by ring))
  exact rigid_gap hl hn dist (gap v (by simp [rad]))
    (gap _ (by rw [add_sub_cancel_left,axis_step]))

lemma grid_point (hn : 1 ≤ n) (he : 0 ≤ e)
    (energy : gridEnergy (P-idealMotion 0 θ l) v n ≤ e^2)
    (d : rad (z-v) ≤ n) :
    ‖P z - rigidAt P v n θ l z‖ ≤ 6*n*e := by
  let Z := P-idealMotion 0 θ l
  have hz : z ∈ gridBox v n := grid_mem.mpr d
  have sq := (single_le_sum (s := gridBox v n)
    (f := fun x => ‖Z x - mean (gridBox v n) Z‖^2) (fun _ _ => sq_nonneg _) hz).trans
    (square_oscillation hn v Z)
  have eq : P z - rigidAt P v n θ l z = Z z - mean (gridBox v n) Z := by
    simp only [Z,rigidAt,idealMotion,Pi.sub_apply,zero_add]
    abel
  rw [eq]
  apply le_of_sq_le_sq _ (by positivity)
  exact (sq.trans (mul_le_mul_of_nonneg_left energy (by positivity))).trans_eq (by ring)

end Orient.Rec
