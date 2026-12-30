import Orient.Vib.Smooth

/-! The square root in `shield` is smooth even where it vanishes:
each unordered pair occurs twice. -/
noncomputable section
open LJ Finset Real Filter Topology Orient.Concrete
namespace Orient.Vib

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma cap_smooth {t : ℝ} (ht : 0 < t) {q : E → Plane}
    (hq : ContDiffAt ℝ 6 q x) : ContDiffAt ℝ 6 (fun u => cap t ‖q u‖) x := by
  by_cases h : q x = 0
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.norm.eventually (gt_mem_nhds
      (show ‖q x‖ < t by simpa [h]))] with y hy
    exact fall_one (by linarith) hy.le
  exact (fall_smooth _ _).contDiffAt.comp x (hq.norm ℝ h)

private def both (S : Finset Lattice) (g : Lattice → Lattice → ℝ) :=
  ∏ i ∈ S, ∏ j ∈ S.erase i, g i j

private lemma both_insert {S : Finset Lattice} {v : Lattice} (hv : v ∉ S)
    (g : Lattice → Lattice → ℝ) (symm : ∀ i j, g i j = g j i) :
    both (insert v S) g = (∏ j ∈ S, g v j)^2 * both S g := by
  have h (i) (hi : i ∈ S) :
      ∏ j ∈ (insert v S).erase i, g i j = g v i * ∏ j ∈ S.erase i, g i j := by
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hv).symm,
      prod_insert (notMem_mono (erase_subset _ _) hv),symm i v]
  rw [both,prod_insert hv,erase_insert hv,prod_congr rfl h,prod_mul_distrib,both,pow_two,mul_assoc]

private lemma smooth_prod {S : Finset Lattice} {f : E → Lattice → ℝ}
    (h : ∀ i ∈ S, ContDiffAt ℝ 6 (fun u => f u i) x) :
    ContDiffAt ℝ 6 (fun u => ∏ i ∈ S, f u i) x := by
  induction S using Finset.induction_on with
  | empty => simp; exact contDiffAt_const
  | insert i S hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma smooth_both {S : Finset Lattice} {g : E → Lattice → Lattice → ℝ}
    (symm : ∀ u i j, g u i j = g u j i) (nn : ∀ u i j, 0 ≤ g u i j)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ContDiffAt ℝ 6 (fun u => g u i j) x) :
    ContDiffAt ℝ 6 (fun u => √(both S (g u))) x := by
  induction S using Finset.induction_on with
  | empty => simp [both]; exact contDiffAt_const
  | @insert v S hv ih =>
    have e (u : E) :
        √(both (insert v S) (g u)) = (∏ j ∈ S, g u v j) * √(both S (g u)) := by
      rw [both_insert hv _ (symm u),Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (prod_nonneg (fun j _ => nn u v j))]
    simp_rw [e]
    exact (smooth_prod (f := fun u => g u v) (S := S) fun j hj =>
      h v (mem_insert_self _ _) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hv).symm).mul
      (ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))

variable {a : Params} {l : ℝ}

structure Margin (a : Params) (l : ℝ) : Prop where
  eta : 0 < a.η
  gap : 2*a.η < l
  beta : 0 < a.β
  tol : 0 < a.pairTol
  small : a.pairTol ≤ 1/8

lemma Margin.apart (m : Margin a l) (S : Finset Lattice) :
    Apart a.η (triPoint l) S := tri_apart (by linarith [m.eta,m.gap]) _

lemma shield_smooth (m : Margin a l) (V : Finset Lattice) {q : E → Patch}
    (hq : ∀ i, ContDiffAt ℝ 6 (fun u => q u i) x) :
    ContDiffAt ℝ 6 (fun u => shield a V (triPoint l) (q u)) x := by
  unfold shield
  apply smooth_both (S := insert 0 V) (g := fun u i j =>
    cap (a.pairTol*√a.β*‖triPoint l i-triPoint l j‖) ‖q u i-q u j‖)
  · intro u i j
    rw [norm_sub_rev (triPoint l i),norm_sub_rev (q u i)]
  · exact fun _ _ _ => (step_unit _).1
  intro i hi j hj ne
  exact cap_smooth (mul_pos (mul_pos m.tol (sqrt_pos.mpr m.beta))
    (m.eta.trans (m.apart _ i hi j hj ne))) ((hq i).sub (hq j))

lemma Margin.outside (m : Margin a l) {z w : Plane} (hz : l ≤ ‖z‖)
    (near : ‖z+(√a.β)⁻¹ • w‖ ≤ a.η) :
    2*(a.pairTol*√a.β*‖z‖) < ‖w‖ := by
  have p := sqrt_pos.mpr m.beta
  have b := norm_sub_le (z+(√a.β)⁻¹ • w) ((√a.β)⁻¹ • w)
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity)] at b
  have c : 2*a.pairTol*‖z‖ < (√a.β)⁻¹*‖w‖ := by
    linarith [m.gap,m.eta,mul_le_mul_of_nonneg_right m.small (norm_nonneg z)]
  rw [lt_inv_mul_iff₀ p] at c
  linarith

omit [NormedSpace ℝ E] in
lemma shield_off (m : Margin a l) (V : Finset Lattice) {q : E → Patch}
    (hq : ∀ i, ContinuousAt (fun u => q u i) x)
    (h : ¬ Apart a.η (triPoint l+(√a.β)⁻¹ • q x) (insert 0 V)) :
    (fun u => shield a V (triPoint l) (q u)) =ᶠ[𝓝 x] fun _ => 0 := by
  unfold Apart at h
  push Not at h
  obtain ⟨i,hi,j,hj,ne,near⟩ := h
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub] at near
  have hh : l ≤ ‖triPoint l i-triPoint l j‖ := by
    rw [triPoint_sub]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_triPoint_sq]
    exact le_mul_of_one_le_right (sq_nonneg l) (one_le_hexNat ⟨_,sub_ne_zero.mpr ne⟩)
  have d := m.outside hh near
  filter_upwards [((hq i).sub (hq j)).norm.eventually (lt_mem_nhds d)] with y hy
  have b := mul_pos (mul_pos m.tol (sqrt_pos.mpr m.beta))
    (m.eta.trans (m.apart _ i hi j hj ne))
  rw [shield,← Real.sqrt_zero]
  congr 1
  apply prod_eq_zero hi
  apply prod_eq_zero (mem_erase.mpr ⟨ne.symm,hj⟩)
  exact fall_zero (by linarith) hy.le

end Orient.Vib
