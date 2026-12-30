import Order.WalkFit
import Order.ShellWindow
import Order.FineDirection

/-! The base angle is chosen before conditioning. The displacement is
centred again at every conditional mean. This keeps the bin uncertainty
out of the logarithmic error from telescoping smaller squares. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete

def readConstant (C : ℝ) := 1000000000*(1+√(576*C))

lemma readConstant_pos (C : ℝ) : 0 < readConstant C := by
  unfold readConstant
  positivity

lemma rigid_compare {R : ℕ} {v : Lattice} {P : Patch} {θ φ l l' d : ℝ}
    (hv : readZone R v) (hd : 0 ≤ d)
    (h : ∀ x, rad x ≤ 8*R → ‖rotP θ (triPoint l x)-rotP φ (triPoint l' x)‖ ≤ d)
    (x : Lattice) (hx : rad x ≤ 8*R) :
    ‖rigidAt P v (R/8) θ l x - rigidAt P v (R/8) φ l' x‖ ≤ 2*d := by
  have t : ‖mean (gridBox v (R/8)) (P-idealMotion 0 θ l) -
      mean (gridBox v (R/8)) (P-idealMotion 0 φ l')‖ ≤ d := by
    apply mean_stability hd
    intro z hz
    simp only [Pi.sub_apply,idealMotion,zero_add,sub_sub_sub_cancel_left]
    rw [norm_sub_rev]
    apply h
    have a := rad_sum (z-v) v
    rw [sub_add_cancel] at a
    have b := grid_mem.mp hz
    have := hv.2
    omega
  rw [rigidAt,rigidAt,idealMotion,idealMotion,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add t (h x hx)).trans_eq (two_mul _).symm)

theorem window_displacement {a : Params} {i s : ℕ} {l l' C : ℝ} {v : Lattice}
    (hr : 1024 ≤ a.R i)
    (mp : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (hc : 0 < C) (rig : Fibre.Mesh.DiscreteRigidity C)
    (hl : 0 < l) (le : l ≤ 1) (b : 0 < a.lam) (drift : a.R i * |l'-l| ≤ a.lam)
    (hv : readZone (a.R i) v) (size : a.R i ≤ 1000000*s) (hs : s ≤ a.R i/8) (G : Plane) :
    ∃ φ : ℝ, ∀ (P : Patch) (E : ℝ), 0 ≤ E →
      (∀ x, readZone (a.R i) x → gridMeasured P l x (a.R i/8) E) →
      s * ‖G-(grad P s v).1‖ ≤ a.lam →
      ∀ m ∈ windows a i, ‖mean m.1 (P-rigidAt P v (a.R i/8) φ l')‖ ≤
        readConstant C*(a.lam+(1+log (relativeSize (a.R i) m.2))*√E) := by
  obtain ⟨φ,best⟩ := fine_direction (l' := l') hl G
  refine ⟨φ,?_⟩
  intro P E he meas close m hm
  let n := a.R i/8
  let e := √(576*C)*√E
  have ep : 0 ≤ e := by unfold e; positivity
  obtain ⟨θ,faces,fit⟩ := grid_fit hc rig hl le he (meas v hv)
  have ref := grid_gradient hl le hc he (by omega) hs faces
  have diff := best (by omega) size b.le ep drift close ref
  have localFit (x) (hx : readZone (a.R i) x) :
      ∃ α, gridEnergy (P-idealMotion 0 α l) x n ≤ e^2 := by
    obtain ⟨α,_,price⟩ := grid_fit hc rig hl le he (meas _ hx)
    exact ⟨α,price⟩
  obtain ⟨_,range,cost⟩ := window_control hr mp hl ep hv fit localFit hm
  have gap : ‖mean m.1 (P-rigidAt P v n φ l') - mean m.1 (P-rigidAt P v n θ l)‖ ≤
      2*(40000000*(a.lam+e)) := by
    apply mean_stability (by positivity)
    intro z hz
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left]
    exact rigid_compare hv (by positivity) diff z (range _ hz)
  obtain ⟨hh,hn,_⟩ := window_range (by omega) mp hm
  have nn := log_nonneg (show 1 ≤ relativeSize (a.R i) m.2 from
    (one_le_div (Nat.cast_pos.mpr hh)).mpr (Nat.cast_le.mpr hn))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add gap cost).trans ?_)
  unfold readConstant
  unfold e at *
  linarith only [mul_nonneg nn ep,ep,b,mul_nonneg (sqrt_nonneg (576*C)) b.le,
    sqrt_nonneg E,mul_nonneg nn (sqrt_nonneg E)]

end Orient.Rec
