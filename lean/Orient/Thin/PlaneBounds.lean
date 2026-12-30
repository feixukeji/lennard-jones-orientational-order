import Orient.Thin.PlaneLimit

/-! The periodic tree bounds imply the plane bounds through order six.
Only convergence of the values on all faces is used. -/
noncomputable section
open Set Filter Topology LJ
open scoped Classical ContDiff
namespace Orient.Thin
variable {k r : ℕ} {U : Correction} {η L b : ℝ}

lemma tree_nonneg (q : Option Period) (x : Args k) (o : Fin r → Op k) :
    0 ≤ tree q x o := by
  unfold tree
  refine Finset.sum_nonneg fun f _ => ?_
  split
  · apply Finset.prod_nonneg
    intro i _
    split
    · exact zero_le_one
    · exact inv_nonneg.mpr (Even.pow_nonneg (by decide : Even 6) _)
  · exact le_rfl

lemma tree_plane_cont (o : Fin r → Op k) : Continuous fun x => tree none x o := by
  unfold tree
  refine continuous_finsetSum _ fun f _ => ?_
  split
  · refine continuous_finsetProd _ fun i _ => ?_
    split
    · exact continuous_const
    · simp only [sepDist]
      apply Continuous.inv₀ _ (fun _ => by positivity)
      fun_prop
  · exact continuous_const

lemma d_in_ball {p : Period} {R : ℝ} (hR : 4*R < p.L) {z : Args k}
    (hz : ∀ i, ‖z i‖ < R) (i j : Fin k) : d p (z i) (z j) = ‖z i-z j‖ := by
  simpa only [Period.shift_zero, add_zero] using
    (d_short (x := z i) (y := z j) (p := p) (v := 0)
      (by rw [Period.shift_zero,add_zero]; linarith [norm_sub_le (z i) (z j),hz i,hz j]))

lemma tree_in_ball {p : Period} {R : ℝ} (hR : 4*R < p.L) {z : Args k}
    (hz : ∀ i, ‖z i‖ < R) (o : Fin r → Op k) :
    tree (some p) z o = tree none z o := by
  have e (i j) : sepDist (some p) (z i) (z j) = sepDist none (z i) (z j) :=
    d_in_ball hR hz i j
  simp only [tree,e]

lemma plane_open (η : ℝ) (k : ℕ) :
    IsOpen {x : Args k | ∀ i j, i ≠ j → η < ‖x i-x j‖} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const
      (((continuous_apply i).sub (continuous_apply j)).norm)

theorem plane_bound_smooth (hr : r ≤ 7) (h : Regular η L U)
    (sm : ∀ {k : ℕ} (σ : Fin k → Bits) {x : Args k}, (∀ i j, i ≠ j → η < ‖x i-x j‖) →
      ∀ A, ContDiffAt ℝ r (fun y => sector none U σ y A) x)
    (hl : ∀ {k : ℕ} (σ : Fin k → Bits) {x : Args k}, (∀ i j, i ≠ j → η < ‖x i-x j‖) →
      ∀ A, Tendsto (fun n => sector (some (growing n)) U σ x A) atTop
        (𝓝 (sector none U σ x A)))
    (hp : opBound η L U r b false) : opBound η L U r b true := by
  intro q hq
  cases q with
  | some p => exact hp (some p) hq
  | none =>
    intro k x σ o ho
    by_contra! hbad
    obtain ⟨c,hc,hc'⟩ := exists_between hbad
    apply hc'.not_ge
    obtain ⟨B,hB⟩ := (finite_range x).isBounded.exists_norm_le
    let R := B+1
    have hR (i) : ‖x i‖ < R := (hB _ (mem_range_self i)).trans_lt (lt_add_one _)
    let s := {z : Args k | ∀ i j, i ≠ j → η < ‖z i-z j‖} ∩
      {z | ∀ i, ‖z i‖ < R} ∩ {z | b * tree none z o < c}
    have hs : IsOpen s := by
      refine ((plane_open _ _).inter ?_).inter
        (isOpen_lt (continuous_const.mul (tree_plane_cont o)) continuous_const)
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const
    have hx : x ∈ s := ⟨⟨ho.1,hR⟩,hc⟩
    have hf : SmoothOn (List.ofFn o).length s (sector none U σ) := by
      rw [List.length_ofFn]
      intro A
      refine hs.contDiffOn_iff.mpr fun z hz => ?_
      exact sm σ hz.1.1 A
    refine test_limit hs hx hf _ (F := fun n => sector (some (growing n)) U σ) ?_
      (fun z hz => hl σ hz.1.1)
    filter_upwards [grows.eventually (eventually_ge_atTop L),
      grows.eventually (eventually_gt_atTop (4*R))] with n hL hR'
    have hsep (z : Args k) (hz : z ∈ s) : ∀ i j, i ≠ j →
        η < sepDist (some (growing n)) (z i) (z j) := by
      intro i j hij
      exact (hz.1.1 i j hij).trans_eq (d_in_ball hR' hz.1.2 i j).symm
    constructor
    · rw [List.length_ofFn]
      intro A
      refine hs.contDiffOn_iff.mpr fun z hz => ?_
      have ht : ContDiffAt ℝ 7 (fun y => sector (some (growing n)) U σ y A) z :=
        face_smooth h _ (by rintro _ e; cases e; exact hL) σ (hsep z hz) A
      exact ht.of_le (by exact_mod_cast hr)
    · intro z hz
      have h1 := hp (some (growing n)) hL k z σ o ⟨hsep z hz,ho.2⟩
      rw [tree_in_ball hR' hz.1.2] at h1
      exact h1.trans hz.2.le

theorem plane_bound_of_tendsto (hr : r ≤ 6) (h : Regular η L U)
    (hl : ∀ {k : ℕ} (σ : Fin k → Bits) {x : Args k}, (∀ i j, i ≠ j → η < ‖x i-x j‖) →
      ∀ A, Tendsto (fun n => sector (some (growing n)) U σ x A) atTop
        (𝓝 (sector none U σ x A)))
    (hp : opBound η L U r b false) : opBound η L U r b true := by
  refine plane_bound_smooth (by omega) h ?_ hl hp
  intro k σ x hx A
  have ht : ContDiffAt ℝ 6 (fun y => sector none U σ y A) x :=
    face_smooth h none (by simp) σ hx A
  exact ht.of_le (by exact_mod_cast hr)

theorem plane_bound (hr : r ≤ 6) (h : Regular η L U) (hv : volBound η L U b)
    (hb : 0 ≤ b) (hp : opBound η L U r b false) : opBound η L U r b true :=
  plane_bound_of_tendsto hr h (fun {_} σ {_} hx => sector_limit h hv hb σ hx) hp

lemma periodic_mono {L' b' : ℝ} (hL : L ≤ L') (hb : b ≤ b')
    (hp : opBound η L U r b false) : opBound η L' U r b' false := by
  intro q hq k x σ o ho
  cases q with
  | none => contradiction
  | some p =>
    exact (hp (some p) (hL.trans hq) k x σ o ho).trans
      (mul_le_mul_of_nonneg_right hb (tree_nonneg _ _ _))

end Orient.Thin
