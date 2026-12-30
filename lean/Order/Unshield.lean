import Order.ActualList

noncomputable section
open LJ hiding phi
open Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q L : ℝ}
  {a : Params} {U : Correction} (G : Net b p y l q)

def raw (a : Params) (U : Correction) (k : ℕ) (s : G.Sites) (u : b.Space) :=
  phi U (offsets (listRadius a*2^k)) k (G.reference true s + G.diff true u s)

theorem unshield (m : Margin a (l/2)) (reg : Regular a.η L U)
    (k : ℕ) (s : G.Sites) (u : b.Space)
    (sep : Apart (l/2) (G.reference true s) (insert 0 (offsets (listRadius a*2^k))))
    (rel : ∀ v ∈ insert 0 (offsets (listRadius a*2^k)),
      ∀ w ∈ insert 0 (offsets (listRadius a*2^k)),
      ‖G.diff true u s v - G.diff true u s w‖ ≤
        a.pairTol * ‖G.reference true s v - G.reference true s w‖) :
    G.item true a U k s (√a.β • u) =
      G.raw a U k s 0 + fderiv ℝ (G.raw a U k s) 0 u - G.raw a U k s u := by
  let V := offsets (listRadius a*2^k)
  let z := G.reference true s
  let D (w : b.Space) := G.diff true w s
  let F (w : b.Space) := phi U V k (z + D w)
  have lin (w v : b.Space) (t : ℝ) : D (w+t • v) = D w + t • D v :=
    funext fun i => G.diff_linear true w v t s i
  have zero : D 0 = 0 := by
    have e : D 0 = D 0 + D 0 := by simpa only [one_smul, zero_add] using lin 0 0 1
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have scale (t : ℝ) (w : b.Space) : D (t • w) = t • D w := by
    simpa only [zero, zero_add] using lin 0 w t
  have apart : Apart a.η z (insert 0 V) := by
    have gap : a.η < l/2 := by linarith only [m.eta, m.gap]
    exact fun i hi j hj ne => gap.trans (sep i hi j hj ne)
  have smooth : ContDiffAt ℝ 6 F 0 := by
    have root (w : b.Space) : (z + D w) 0 = 0 := by
      simp [z, D, G.reference_zero, G.diff_zero]
    have hv : 0 ∉ V := by simp [V, offsets_iff]
    exact phi_smooth reg m.eta.le root hv (by rw [zero, add_zero]; exact apart)
      (fun i => contDiffAt_const.add (G.diff_smooth true s i).contDiffAt) k
  have linear (w : b.Space) :
      deriv (fun t : ℝ => phi U V k (z + t • D w)) 0 = fderiv ℝ F 0 w := by
    simpa only [zero_add, F, scale] using
      (Mod.Line.along (smooth.of_le (m := 2) (by norm_num)) w).first.deriv
  have full : shield a V z (√a.β • D u) = 1 :=
    full_shield V m.beta m.tol (fun i hi j hj ne => m.eta.trans (apart i hi j hj ne)) rel
  have hp := (Real.sqrt_pos.mpr m.beta).ne'
  change extendedList a U V k z (D (√a.β • u)) = F 0 + fderiv ℝ F 0 u - F u
  dsimp only [extendedList]
  rw [linear, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hp, scale, full, one_mul,
    inv_smul_smul₀ hp]
  simp only [F, zero, zero_smul, add_zero]

end Orient.Vib.Pinned.Net
