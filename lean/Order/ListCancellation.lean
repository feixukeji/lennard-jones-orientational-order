import Order.SmallLists

noncomputable section
open LJ hiding phi
open Finset Real
namespace Orient.Vib.Mod
open Concrete FinVol

theorem linear_cancel {a : Params} {U : Correction} {L x : ℝ}
    (m : Margin a x) (reg : Regular a.η L U) {M : ℕ} (hm : 0 < M)
    (k : ℕ) (u : Field M) :
    let V := offsets (listRadius a*2^k)
    let z := triPoint x
    (∑ i, deriv (fun t : ℝ => phi U V k (z+t • relative i u)) 0) = 0 := by
  intro V z
  let o : Sites M := (⟨0, hm⟩, ⟨0, hm⟩)
  let F (w : Field M) := phi U V k (z + relative o w)
  have smooth : ContDiffAt ℝ 6 F 0 := by
    have root (w : Field M) : (z + relative o w) 0 = 0 := by
      have e : z 0 = 0 := by ext d; fin_cases d <;> simp [z, triPoint]
      simp [e, relative, at_zero]
    have hv : 0 ∉ V := by simp [V, offsets_iff]
    have zero : relative o 0 = 0 := by simpa using relative_smul o 0 0
    exact phi_smooth reg m.eta.le root hv (by rw [zero, add_zero]; exact m.apart _)
      (fun j => contDiffAt_const.add (relative_smooth o j).contDiffAt) k
  have linear (w : Field M) :
      deriv (fun t : ℝ => phi U V k (z + t • relative o w)) 0 = fderiv ℝ F 0 w := by
    simpa only [zero_add, F, relative_smul] using
      (Line.along (smooth.of_le (m := 2) (by norm_num)) w).first.deriv
  choose p hp using transitive hm o
  let W (i : Sites M) := move hm (p i) u
  have shift (i : Sites M) : periodic (W i) o = periodic u i := by
    unfold W
    rw [shifted, hp]
  have rel (i : Sites M) : relative o (W i) = relative i u := by
    funext v
    rw [relative, relative, shift, show W i o = u i from congrArg u (hp i)]
  -- Each site sees a permutation of the original field in the sum of translates.
  have constant : (∑ i, W i) = fun _ => ∑ i, u i := by
    funext j
    obtain ⟨v, rfl⟩ := transitive hm o j
    rw [Finset.sum_apply, ← Equiv.sum_comp (translation hm v) u]
    refine sum_congr rfl fun i _ => ?_
    rw [← reindex hm (W i) o v, shift, reindex hm]
  have cancel : relative o (∑ i, W i) = 0 := by
    funext v
    rw [constant, relative, reindex hm]
    exact sub_self _
  simp_rw [← rel, linear]
  rw [← map_sum, ← linear]
  simp [cancel]

end Orient.Vib.Mod
