import Order.ShellPrediction

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete

theorem label_distance {R k m : ℕ} {l e : ℝ} {S : Set Plane} {F : Plane → Plane}
    {P W : Patch} {t : Plane} {α : ℝ} {v w x y : Lattice}
    (hr : 1000000 ≤ R) (hl : 0 < l) (he : 0 ≤ e) (small : 10^18*e ≤ l)
    (a : walkZone R v) (b : walkZone R w) (hk : k ≤ 320000) (hm : m ≤ 320000)
    (p : LocalChart S l (walkRadius R) v P) (q : LocalChart S l (walkRadius R) w W)
    (left : follows R l e F (idealMotion t α l) k v P)
    (right : follows R l e F (idealMotion t α l) m w W)
    (dx : rad (x-v) ≤ walkRadius R/4) (dy : rad (y-w) ≤ walkRadius R/4)
    (eq : P x = W y) : x = y := by
  let n := walkRadius R
  have hn : 12 ≤ n := (walk_bounds hr).1
  have room {u : Lattice} (d : rad u ≤ n/4) : hex u + 4*(n/2) ≤ 4*n := by
    have bound : hex u ≤ 2*rad u := by unfold hex rad; omega
    omega
  have same : mean (hexDisc x (n/3)) (F ∘ P) = mean (hexDisc y (n/3)) (F ∘ W) := by
    rw [hex_mean, hex_mean]
    exact frame_average hl (p.shift_frame (s := n/2) (room dx))
      (q.shift_frame (s := n/2) (room dy)) (by simpa only [add_zero] using eq) F (by omega)
  have close {u z : Lattice} {j : ℕ} {Q : Patch} (zone : walkZone R u) (count : j ≤ 320000)
      (h : follows R l e F (idealMotion t α l) j u Q) (d : rad (z-u) ≤ n/4) :
      ‖mean (hexDisc z (n/3)) (F ∘ Q) - idealMotion t α l z‖ ≤ 10^14*e := by
    obtain ⟨θ, fit, near⟩ := h
    have avg := hex_prediction hn he fit (z := z) (by omega)
    have reach : rad (z-u) ≤ n := by omega
    have le : (j:ℝ) ≤ 320000 := by exact_mod_cast count
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add avg (near z (walk_span hr zone reach))).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right le he, he]
  have hx := close a hk left dx
  have hy := close b hm right dy
  rw [norm_sub_rev, same] at hx
  have gap : ‖idealMotion t α l x - idealMotion t α l y‖ < l :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_le_add hx hy).trans_lt (by linarith only [small, hl]))
  rw [rigid_offset, LinearIsometryEquiv.norm_map, triPoint_smul, norm_smul,
    Real.norm_of_nonneg hl.le] at gap
  apply Rigid.lattice_sep
  rw [dist_eq_norm, triPoint_sub]
  exact (mul_lt_mul_iff_right₀ hl).mp (by rwa [mul_one])

end Orient.Rec
