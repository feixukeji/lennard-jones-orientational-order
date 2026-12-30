import Order.DefectGraph
import Order.ListSecond
import Order.ShieldFactors

noncomputable section
open LJ hiding phi
open Real Finset Filter Topology
namespace Orient.Vib.Mod
open Concrete

variable {a : Params} {U : Correction} {l L : ℝ} {V : Finset Lattice} {z : Patch}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma shield_off_at (m : Margin a l) (sep : Apart l z (insert 0 V))
    {q : E → Patch} {x : E} (hq : ∀ i, ContinuousAt (fun u => q u i) x)
    (h : ¬ Apart a.η (z+(√a.β)⁻¹ • q x) (insert 0 V)) :
    (fun u => shield a V z (q u)) =ᶠ[𝓝 x] fun _ => 0 := by
  unfold Apart at h
  push Not at h
  obtain ⟨i, hi, j, hj, ne, near⟩ := h
  simp only [Pi.add_apply, Pi.smul_apply, add_sub_add_comm, ← smul_sub] at near
  have dist := sep i hi j hj ne
  have outside := m.outside dist.le near
  filter_upwards [((hq i).sub (hq j)).norm.eventually (lt_mem_nhds outside)] with u hu
  have pos := mul_pos (mul_pos m.tol (sqrt_pos.mpr m.beta))
    ((show 0 < l by linarith only [m.gap, m.eta]).trans dist)
  rw [shield, ← Real.sqrt_zero]
  congr 1
  apply prod_eq_zero hi
  apply prod_eq_zero (mem_erase.mpr ⟨ne.symm, hj⟩)
  exact fall_zero (by linarith only [pos]) hu.le

private lemma smooth_factors {ι : Type} (S : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ S, ContDiff ℝ 6 (f i)) : ContDiff ℝ 6 (fun u => ∏ i ∈ S, f i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiff_const
  | @insert i S hi ih =>
    simp_rw [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma affine_line (a b : ℝ) : Line (fun t : ℝ => a + t*b) b 0 := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => a + s*b) b t := Line.affine a b t
  refine ⟨.of_forall fun t => (d t).differentiableAt, d 0, ?_⟩
  exact (hasDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq (.of_forall fun t => (d t).deriv)

theorem extended_smooth (m : Margin a l) (h : Regular a.η L U)
    (hv : 0 ∉ V) (sep : Apart l z (insert 0 V)) (hz : z 0 = 0)
    (q : E → Patch) (hq : ∀ u, q u 0 = 0) (sm : ∀ i, ContDiff ℝ 6 (fun u => q u i))
    (lin : ∀ u v (t : ℝ), q (u+t • v) = q u + t • q v) (k : ℕ) :
    ContDiff ℝ 6 (fun u => extendedList a U V k z (q u)) ∧ ∀ u v,
      D₂ (fun w => extendedList a U V k z (q w)) u v v =
        -deriv (deriv (fun t : ℝ =>
          shield a V z (q u+t • q v) * phi U V k (z+(√a.β)⁻¹ • (q u+t • q v)))) 0 := by
  let s := (√a.β)⁻¹
  let F (u : E) := phi U V k (z + q u)
  have gap : a.η < l := by linarith only [m.eta, m.gap]
  have zero : q 0 = 0 := by
    have e : q 0 = q 0 + q 0 := by simpa only [one_smul, zero_add] using lin 0 0 1
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have scale (t : ℝ) (w : E) : q (t • w) = t • q w := by
    simpa only [zero, zero_add] using lin 0 w t
  have root (w : E) : (z + q w) 0 = 0 := by simp [hz, hq]
  have regular (w : E) (apart : Apart a.η (z + q w) (insert 0 V)) : ContDiffAt ℝ 6 F w :=
    phi_smooth h m.eta.le root hv apart
      (fun i => contDiffAt_const.add (sm i).contDiffAt) k
  have atZero : ContDiffAt ℝ 6 F 0 := by
    apply regular
    rw [zero, add_zero]
    exact fun i hi j hj ne => gap.trans (sep i hi j hj ne)
  have linear (w : E) :
      deriv (fun t : ℝ => phi U V k (z + t • q w)) 0 = fderiv ℝ F 0 w := by
    simpa only [zero_add, F, scale] using
      (Line.along (atZero.of_le (m := 2) (by norm_num)) w).first.deriv
  have guard : ContDiff ℝ 6 (fun w => shield a V z (q w)) := by
    obtain ⟨S, _, mem, factors⟩ := shield_factors V
    simp_rw [factors]
    apply smooth_factors S
    intro i hi
    obtain ⟨left, right, ne⟩ := mem i hi
    have dist := (m.eta.trans gap).trans (sep _ left _ right ne)
    rw [contDiff_iff_contDiffAt]
    exact fun w => cap_smooth (mul_pos (mul_pos m.tol (sqrt_pos.mpr m.beta)) dist)
      ((sm i.1).contDiffAt.sub (sm i.2).contDiffAt)
  have eq (w : E) : extendedList a U V k z (q w) =
      phi U V k z + s * fderiv ℝ F 0 w - shield a V z (q w) * F (s • w) := by
    rw [← linear]
    simp only [extendedList, F, scale, zero_smul, add_zero, s]
  have smooth : ContDiff ℝ 6 (fun w => extendedList a U V k z (q w)) := by
    simp_rw [eq]
    rw [contDiff_iff_contDiffAt]
    intro w
    apply (contDiffAt_const.add (contDiffAt_const.mul (fderiv ℝ F 0).contDiff.contDiffAt)).sub
    by_cases apart : Apart a.η (z + s • q w) (insert 0 V)
    · rw [← scale] at apart
      exact guard.contDiffAt.mul ((regular _ apart).comp w (f := fun u => s • u) (by fun_prop))
    have off := shield_off_at m sep (q := q) (x := w)
      (fun i => (sm i).continuous.continuousAt) apart
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (off.mono fun _ h => mul_eq_zero_of_left h _)
  refine ⟨smooth, fun u v => ?_⟩
  let A := phi U V k z + s * fderiv ℝ F 0 u
  let B := s * fderiv ℝ F 0 v
  have path := (affine_line A B).sub
    (Line.along ((smooth.of_le (m := 2) (by norm_num)).contDiffAt (x := u)) v)
  have along : (fun t : ℝ => shield a V z (q u + t • q v) *
      phi U V k (z + (√a.β)⁻¹ • (q u + t • q v))) =
      fun t : ℝ => A + t*B - extendedList a U V k z (q (u + t • v)) := by
    funext t
    rw [eq, map_add, map_smul, smul_eq_mul]
    unfold A B F
    rw [scale, lin]
    unfold s
    ring
  rw [along, path.second.deriv, zero_sub, neg_neg]

end Orient.Vib.Mod
