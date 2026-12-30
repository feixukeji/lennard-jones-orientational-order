import Order.ShortWalk
import Order.GridOverlap
import Order.SquareLog
import Order.WindowShape

/-! Comparison to the motion at the initial square. Only the final
comparison to a small window depends on its relative size. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

variable {R : ℕ} {v w z : Lattice} {P : Patch} {l e θ C E : ℝ}

theorem walk_fit (hr : 1024 ≤ R) (hl : 0 < l) (he : 0 ≤ e)
    (atV : shell (2*R/3) (13*R/2) v) (atW : shell (2*R/3) (13*R/2) w)
    (start : gridEnergy (P-idealMotion 0 θ l) v (R/8) ≤ e^2)
    (localFit : ∀ x, shell (2*R/3) (13*R/2) x →
      ∃ φ, gridEnergy (P-idealMotion 0 φ l) x (R/8) ≤ e^2) :
    ∃ φ, gridEnergy (P-idealMotion 0 φ l) w (R/8) ≤ e^2 ∧
      ∀ z, rad z ≤ 8*R →
      ‖rigidAt P v (R/8) θ l z-rigidAt P w (R/8) φ l z‖ ≤ 500000000*e := by
  let n := R/8
  let T := rigidAt P v n θ l
  let F (x : Lattice) (k : ℕ) := ∃ φ, gridEnergy (P-idealMotion 0 φ l) x n ≤ e^2 ∧
    ∀ z, rad z ≤ 8*R → ‖T z - rigidAt P x n φ l z‖ ≤ k*(100000*e)
  have first : F v 0 := ⟨θ,start,by simp [T]⟩
  have step (x y : Lattice) (k : ℕ) (_ : k < 8*512)
      (hx : shell (2*R/3) (13*R/2) x) (hy : shell (2*R/3) (13*R/2) y)
      (jump : rad (y-x) ≤ n/4) (h : F x k) : F y (k+1) := by
    obtain ⟨φ,fit,gap⟩ := h
    obtain ⟨α,now⟩ := localFit y hy
    refine ⟨α,now,fun z hz => ?_⟩
    have d : rad (z-x) ≤ 128*n :=
      (rad_dist _ _).trans (by have := hx.2; unfold n; omega)
    have err := overlap_gap hl (by unfold n; omega) he fit now jump (fun _ _ _ => rfl) d
    refine (norm_sub_le_norm_sub_add_norm_sub _ (rigidAt P x n φ l z) _).trans
      ((add_le_add (gap z hz) err).trans ?_)
    push_cast
    linarith only [he]
  obtain ⟨k,hk,φ,fit,control⟩ := short_walk (M := 512) (d := n/4)
    (by unfold n; omega) (by unfold n; omega) atV atW F first step
  refine ⟨φ,fit,fun z hz => (control z hz).trans ?_⟩
  have cap : (k:ℝ) ≤ 4096 := by exact_mod_cast hk
  linarith only [he,mul_le_mul_of_nonneg_right cap he]

lemma window_control {a : Params} {i : ℕ} (hr : 1024 ≤ a.R i)
    (mp : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (hl : 0 < l) (he : 0 ≤ e) (atV : shell (2*a.R i/3) (13*a.R i/2) v)
    (start : gridEnergy (P-idealMotion 0 θ l) v (a.R i/8) ≤ e^2)
    (localFit : ∀ x, shell (2*a.R i/3) (13*a.R i/2) x →
      ∃ φ, gridEnergy (P-idealMotion 0 φ l) x (a.R i/8) ≤ e^2)
    {m : Observation} (hm : m ∈ windows a i) :
    m.1.Nonempty ∧ (∀ z ∈ m.1, rad z ≤ 8*a.R i) ∧
    ‖mean m.1 (P-rigidAt P v (a.R i/8) θ l)‖ ≤
      600000000*(1+log (relativeSize (a.R i) m.2))*e := by
  obtain ⟨w,lo,hi,s,hs,sn,scale,big,sub⟩ := window_shape hr mp hm
  obtain ⟨hh,hn,_⟩ := window_range (by omega) mp hm
  obtain ⟨φ,fit,gap⟩ := walk_fit hr hl he atV (w := w) ⟨by omega,by omega⟩ start localFit
  have pos : 0 < s^2 := by positivity
  have ne : m.1.Nonempty := card_pos.mp (by omega)
  have bound (z) (hz : z ∈ m.1) : rad z ≤ 8*a.R i := by
    have h := grid_mem.mp (sub hz)
    have t := rad_sum (z-w) w
    rw [sub_add_cancel] at t
    omega
  have near : ‖mean m.1 (P-rigidAt P w (a.R i/8) φ l)‖ ≤
      240*(1+log (relativeSize (a.R i) m.2))*e := by
    rw [rigid_shift_mean _ _ _ _ _ _ ne]
    exact square_log hs sn (Nat.div_le_self _ _) hh hn scale big sub he fit
  have err : ‖mean m.1 (P-rigidAt P v (a.R i/8) θ l) -
      mean m.1 (P-rigidAt P w (a.R i/8) φ l)‖ ≤ 500000000*e := by
    apply mean_stability (by positivity)
    intro z hz
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left,norm_sub_rev]
    exact gap z (bound z hz)
  have nn : 0 ≤ log (relativeSize (a.R i) m.2) :=
    log_nonneg ((one_le_div (Nat.cast_pos.mpr hh)).mpr (Nat.cast_le.mpr hn))
  exact ⟨ne,bound,(norm_le_norm_sub_add _ _).trans ((add_le_add err near).trans
    (by linarith only [he,mul_nonneg nn he]))⟩

end Orient.Rec
