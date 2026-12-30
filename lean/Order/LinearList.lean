import Order.JointSupport
import Order.ActualList

noncomputable section
open LJ hiding phi
open Real Finset
namespace Orient.Vib.Mod
open Concrete

def listDifference (a : Params) (U : Correction) (V : Finset Lattice) (k : ℕ) (z q : Patch) :=
  phi U V k z - guarded a U V k z q

lemma difference_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {z q : E → Patch} {a : Params} {l L : ℝ} {U : Correction} {V : Finset Lattice}
    (m : Margin a l) (reg : Regular a.η L U) (nz : 0 ∉ V)
    (sep : Apart l (z x) (insert 0 V)) (z0 : ∀ u, z u 0 = 0) (q0 : ∀ u, q u 0 = 0)
    (hz : ∀ i, ContDiffAt ℝ 6 (fun u => z u i) x)
    (hq : ∀ i, ContDiffAt ℝ 6 (fun u => q u i) x) (k : ℕ) :
    ContDiffAt ℝ 6 (fun u => listDifference a U V k (z u) (q u)) x := by
  have gap : a.η < l := by linarith only [m.eta, m.gap]
  have apart : Apart a.η (z x) (insert 0 V) :=
    fun i hi j hj ne => gap.trans (sep i hi j hj ne)
  exact (phi_smooth reg m.eta.le z0 nz apart hz k).sub
    (joint_guarded m reg nz sep z0 q0 hz hq k)

lemma difference_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Params} {l L : ℝ} {U : Correction} {V : Finset Lattice} {z : Patch}
    (m : Margin a l) (reg : Regular a.η L U) (nz : 0 ∉ V)
    (sep : Apart l z (insert 0 V)) (z0 : z 0 = 0)
    (q : E → Patch) (hq : ∀ u, q u 0 = 0) (sm : ∀ i, ContDiff ℝ 6 (fun u => q u i))
    (lin : ∀ u v (t : ℝ), q (u+t • v) = q u + t • q v) (k : ℕ) :
    ∃ g : E →L[ℝ] ℝ, ∀ u, extendedList a U V k z (q u) =
      listDifference a U V k z (q u) + g u := by
  let F (u : E) := phi U V k (z + q u)
  have zero : q 0 = 0 := by
    simpa only [zero_add, one_smul, left_eq_add] using lin 0 0 1
  have scale (t : ℝ) (u : E) : q (t • u) = t • q u := by
    simpa only [zero, zero_add] using lin 0 u t
  have root (u : E) : (z + q u) 0 = 0 := by simp [z0, hq]
  have apart : Apart a.η (z + q 0) (insert 0 V) := by
    rw [zero, add_zero]
    have gap : a.η < l := by linarith only [m.eta, m.gap]
    exact fun i hi j hj ne => gap.trans (sep i hi j hj ne)
  have smooth : ContDiffAt ℝ 6 F 0 :=
    phi_smooth reg m.eta.le root nz apart (fun i => contDiffAt_const.add (sm i).contDiffAt) k
  refine ⟨(√a.β)⁻¹ • fderiv ℝ F 0, fun u => ?_⟩
  have linear : deriv (fun t : ℝ => phi U V k (z + t • q u)) 0 = fderiv ℝ F 0 u := by
    simpa only [zero_add, F, scale] using
      (Line.along (smooth.of_le (m := 2) (by norm_num)) u).first.deriv
  simp only [extendedList, listDifference, guarded, zero_smul, add_zero, linear,
    smul_apply, smul_eq_mul]
  exact add_sub_right_comm _ _ _

end Orient.Vib.Mod
