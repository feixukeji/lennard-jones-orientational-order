import LJLow.CrOccupancy

/-! # The trace and divergence at good and exceptional particles -/

open Set Filter Topology
namespace LJ.Low
open LJ LowStatement
variable {N R : ℕ} {S B : Finset Site} {ℓ τ Cψ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {ψ : Plane → ℝ} {x : Mob N} {i : Fin N}

noncomputable def rowMass (A : Mob N →L[ℝ] Plane) : ℝ :=
  ∑ j : Coord N, ‖A (dirVec j)‖ ^ 2

noncomputable def rowTrace (A : Mob N →L[ℝ] Plane) (i : Fin N) : ℝ :=
  ∑ a : Fin 2, A (dirVec (i,a)) a

lemma norm_dirVec (j : Coord N) : ‖dirVec j‖ = 1 := by
  rw [dirVec, Pi.norm_single, PiLp.norm_single, norm_one]

lemma rowTrace_bound (A : Mob N →L[ℝ] Plane) (i : Fin N) : |rowTrace A i| ≤ 2 * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖A‖ ?_).trans_eq (by simp [nsmul_eq_mul])
  intro a _
  exact (abs_apply_le _ _).trans ((A.le_opNorm _).trans (by rw [norm_dirVec, mul_one]))

/-- The bound uses the supremum norm on configurations. Testing the
scalar row on its own coefficients avoids a factor depending on N. -/
lemma rowMass_bound (A : Mob N →L[ℝ] Plane) : rowMass A ≤ 4 * ‖A‖ ^ 2 := by
  have h : ∀ b : Fin 2, (∑ j : Coord N, (A (dirVec j) b) ^ 2) ≤ 2 * ‖A‖ ^ 2 := by
    intro b
    let u : Mob N := fun i => WithLp.toLp 2 fun a => A (dirVec (i,a)) b
    have hn : ‖u‖ ≤ 2 * ‖A‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have hc (a : Fin 2) : |u i a| ≤ ‖A‖ :=
        (abs_apply_le (A (dirVec (i,a))) b).trans ((A.le_opNorm (dirVec (i,a))).trans (by rw [norm_dirVec, mul_one]))
      have hs (a) := pow_le_pow_left₀ (abs_nonneg _) (hc a) 2
      simp only [sq_abs] at hs
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_two]
      linarith [hs 0, hs 1, sq_nonneg ‖A‖]
    have he : ∑ j : Coord N, (A (dirVec j) b) ^ 2 = A u b := by
      simp only [pow_two]
      exact lin_dirVec u ((EuclideanSpace.proj b).comp A)
    rw [he]
    exact (le_abs_self _).trans ((abs_apply_le _ _).trans
      ((A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring))))
  unfold rowMass
  simp_rw [norm_two]
  rw [Finset.sum_add_distrib]
  linarith [h 0, h 1]

lemma traceSq_le_rows {F : Mob N → Mob N} (hF : DifferentiableAt ℝ F x) :
    traceSq F x ≤ ∑ i, rowMass (rowD F x i) := by
  let a := fun j k : Coord N => entry j (fderiv ℝ F x (dirVec k))
  have hs : ∑ j, ∑ k, a j k ^ 2 = ∑ i, rowMass (rowD F x i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, rowMass]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rowD_apply hF, norm_two, Fin.sum_univ_two]; rfl
  have ht : ∑ j, ∑ k, a k j ^ 2 = ∑ i, rowMass (rowD F x i) := by rw [Finset.sum_comm]; exact hs
  rw [traceSq_entries]
  calc
    _ ≤ ∑ j, ∑ k, (a k j ^ 2 + a j k ^ 2) / 2 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      change a k j * a j k ≤ _
      nlinarith [sq_nonneg (a k j - a j k)]
    _ = _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [hs, ht]; ring

lemma divg_rows {F : Mob N → Mob N} (hF : DifferentiableAt ℝ F x) :
    divg F x = ∑ i, rowTrace (rowD F x i) i := by
  simp only [divg, rowTrace, rowD_apply hF, dirVec]

lemma patch_mass {φ : Site → Fin N} (hφ : InjOn φ (patSet R))
    (hk : ∑ v ∈ patSet R, fieldKer B v ^ 2 ≤ 1) :
    rowMass (patchD B R (fun v => (Sum.inl (φ v) : Tag S N))) ≤ 2 := by
  classical
  let L := fun v => (Sum.inl (φ v) : Tag S N)
  have hL : InjOn L (patSet R) := fun _ hv _ hw he => hφ hv hw (Sum.inl.inj he)
  unfold rowMass
  rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ ((patSet R).image φ)) ?_,
    Finset.sum_image hφ]
  · have he : ∀ v ∈ patSet R, ∑ a, ‖patchD B R L (dirVec (φ v,a))‖ ^ 2 = 2 * fieldKer B v ^ 2 := by
      intro v hv
      have h : ∀ a, ‖patchD B R L (dirVec (φ v,a))‖ ^ 2 = fieldKer B v ^ 2 := by
        intro a
        rw [dirVec, patchD_mobile hL hv (show L v = Sum.inl (φ v) from rfl), norm_smul,
          PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum]
    linarith
  · intro j _ hj
    have hh : ∀ v ∈ patSet R, L v ≠ Sum.inl j :=
      fun v hv h => hj (Finset.mem_image.mpr ⟨v,hv,Sum.inl.inj h⟩)
    exact Finset.sum_eq_zero fun a _ => by
      change ‖patchD B R L (Pi.single j (EuclideanSpace.single a 1))‖ ^ 2 = 0
      rw [patchD_outside hh]; simp

lemma clear_rows (hl : 0 < ℓ) (ht : 0 < τ) (hθ : Cutoffs θ₀ θ₁) (hw : WallCut ℓ Cψ S ψ)
    (hc : ∀ Y z Φ, IsPattern ℓ τ R Y z Φ → patField θ₀ θ₁ B ℓ τ R Y z = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    (hk : ∑ v ∈ patSet R, fieldKer B v ^ 2 ≤ 1)
    (hi : Function.Injective (atTag (S := S) ℓ x)) (hg : ClearPatch ℓ τ R S x i) :
    let A := rowD (crField θ₀ θ₁ ψ B ℓ τ R S) x i
    rowTrace A i = 2 * fieldKer B 0 ∧ rowMass A ≤ 2 := by
  obtain ⟨⟨φ,h0,hp,hs,hb⟩,hwall⟩ := hg
  let L := fun v => (Sum.inl (φ v) : Tag S N)
  have hφ : InjOn φ (patSet R) := fun _ hv _ hu he => hp.inj hv hu (congrArg x he)
  have hL : InjOn L (patSet R) := fun _ hv _ hu he => hφ hv hu (Sum.inl.inj he)
  have hw' : ∀ᶠ z in 𝓝 (x i), ψ z = 1 := by
    filter_upwards [Metric.ball_mem_nhds _ hl] with z hz
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
    exact hw.one z fun p hp => by linarith [hwall p hp, norm_sub_le_norm_sub_add_norm_sub (x i) z (triPoint ℓ p)]
  have hd := (crField_plateau hl ht hi hθ hc L hp hs hb hw').2.fderiv
  change rowTrace (fderiv ℝ _ x) i = _ ∧ rowMass (fderiv ℝ _ x) ≤ 2
  rw [hd]
  refine ⟨?_,patch_mass hφ hk⟩
  have he : L 0 = Sum.inl i := by simp [L,h0]
  have h : ∀ a, patchD B R L (dirVec (i,a)) a = fieldKer B 0 := by
    intro a
    rw [dirVec, patchD_mobile hL (zero_mem_patSet R) he]
    simp
  unfold rowTrace
  rw [Fin.sum_univ_two, h, h, two_mul]

end LJ.Low
