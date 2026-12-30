import Order.CollarCut
import Order.CollarSlots

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol

def pull {M : ℕ} (hm : 0 < M) (i : Sites M) (D : Finset Lattice)
    (ζ : Lattice → ℝ) (j : Sites M) :=
  ∑ v ∈ D, if translation hm v i = j then ζ v else 0

theorem pull_spec {M : ℕ} (hm : 0 < M) (i : Sites M) {D : Finset Lattice} (fit : Fits D M)
    (ζ : Lattice → ℝ) {R K : ℝ} (hk : 0 ≤ K)
    (safe : ∀ v, ζ v ≠ 0 → ∀ w, distance v w ≤ R → w ∈ D)
    (lip : ∀ v w, |ζ v - ζ w| ≤ K*distance v w) :
    let f := pull hm i D ζ
    (∀ v ∈ D, f (translation hm v i) = ζ v) ∧
    (∀ j, f j ≠ 0 → ∃ v ∈ D, translation hm v i = j ∧ ζ v ≠ 0) ∧
    ∀ j v, distance 0 v ≤ R → |f (translation hm v j) - f j| ≤ K*distance 0 v := by
  intro f
  have read (v) (hv : v ∈ D) : f (translation hm v i) = ζ v := by
    unfold f pull
    rw [sum_eq_single_of_mem v hv, ite_eq_left rfl]
    intro w hw ne
    obtain ⟨a, b, c, d⟩ := fit w hw v hv
    exact ite_eq_right fun eq => ne (Mod.local_inj hm i a b c d eq)
  have lift (j) (hj : f j ≠ 0) : ∃ v ∈ D, translation hm v i = j ∧ ζ v ≠ 0 := by
    unfold f pull at hj
    obtain ⟨v, hv, nz⟩ := exists_ne_zero_of_sum_ne_zero hj
    split at nz
    next eq => exact ⟨v, hv, eq, nz⟩
    contradiction
  refine ⟨read, lift, ?_⟩
  have forward (j) (hj : f j ≠ 0) (v : Lattice) (hv : distance 0 v ≤ R) :
      |f (translation hm v j) - f j| ≤ K * distance 0 v := by
    obtain ⟨u, hu, rfl, nz⟩ := lift j hj
    have dist : distance u (u+v) = distance 0 v := by simp [distance]
    have mem := safe u nz (u+v) (dist.trans_le hv)
    have shift : translation hm v (translation hm u i) = translation hm (u+v) i :=
      ((torus hm 0).shift u v i).symm
    rw [shift, read _ mem, read _ hu, abs_sub_comm, ← dist]
    exact lip _ _
  intro j v hv
  rcases eq_or_ne (f j) 0 with zero | nz
  swap
  · exact forward j nz v hv
  rcases eq_or_ne (f (translation hm v j)) 0 with zero' | nz
  · rw [zero, zero', sub_self, abs_zero]
    exact mul_nonneg hk ((abs_nonneg _).trans (le_max_left _ _))
  have neg : distance 0 (-v) = distance 0 v := by simp [distance]
  have back := forward _ nz (-v) (neg.trans_le hv)
  have cancel : translation hm (-v) (translation hm v j) = j := by
    unfold translation
    rw [← Crystal.shift, add_neg_cancel, Crystal.zero]
  rwa [cancel, neg, abs_sub_comm] at back

end Orient.Vib.Block
