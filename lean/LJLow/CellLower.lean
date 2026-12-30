import LJLow.LowerB

/-!
# Lower bounds for configuration integrals by small displacements

`cell_lower` restricts a configuration integral to small displacements of a reference configuration, and
`flip_lower` is Jensen's inequality for the change of sign of all displacements, which removes the odd
part of the energy.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace LJ.Low

open LJ

section
variable {κ : Type} [Fintype κ]

/-- Jensen's inequality for the change of sign of all displacements. -/
lemma flip_lower {D : Set Plane} (hD : MeasurableSet D) (hs : ∀ v ∈ D, -v ∈ D) {U Q : (κ → Plane) → ℝ}
    (hU : Measurable U) {t : ℝ} (ht : 0 ≤ t) (h : ∀ u : κ → Plane, (∀ i, u i ∈ D) → U u + U (-u) ≤ Q u) :
    ∫⁻ u in {u : κ → Plane | ∀ i, u i ∈ D}, ENNReal.ofReal (Real.exp (-(t / 2) * Q u)) ≤
      ∫⁻ u in {u : κ → Plane | ∀ i, u i ∈ D}, ENNReal.ofReal (Real.exp (-t * U u)) := by
  classical
  set B : Set (κ → Plane) := {u | ∀ i, u i ∈ D} with hB
  have hBm : MeasurableSet B := measurableSet_pi hD
  set E : (κ → Plane) → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-t * U u)) with hE
  have hEm : Measurable E := (Real.measurable_exp.comp (hU.const_mul _)).ennreal_ofReal
  have hp : MeasurePreserving (fun u : κ → Plane => -u) := by
    have := flip_mp (κ := κ) fun _ => True
    simp only [ite_true] at this
    exact this
  have hpre : (fun u : κ → Plane => -u) ⁻¹' B = B := by
    ext u
    exact forall_congr' fun i => ⟨fun h => by simpa using hs _ h, hs _⟩
  have h1 : ∫⁻ u in B, E u = ∫⁻ u in B, E (-u) := by
    have := hp.setLIntegral_comp_preimage hBm hEm
    rw [hpre] at this
    exact this.symm
  have h2 : 2 * ∫⁻ u in B, ENNReal.ofReal (Real.exp (-(t / 2) * Q u)) ≤ 2 * ∫⁻ u in B, E u := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    calc _ ≤ ∫⁻ u in B, E u + E (-u) := by
          refine setLIntegral_mono' hBm fun u hu => ?_
          simp only [hE]
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          have e2 : 2 * ENNReal.ofReal (Real.exp (-(t / 2) * Q u)) = ENNReal.ofReal (2 * Real.exp (-(t / 2) * Q u)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          rw [e2]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : Real.exp (-(t / 2) * Q u) ≤ Real.exp (-t * U u / 2) * Real.exp (-t * U (-u) / 2) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_left (h u hu) ht
            linarith
          have h4 : ∀ x : ℝ, Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := fun x => by
            rw [← Real.exp_add]; congr 1; ring
          rw [h4 (-t * U u), h4 (-t * U (-u))]
          nlinarith [sq_nonneg (Real.exp (-t * U u / 2) - Real.exp (-t * U (-u) / 2))]
      _ = 2 * ∫⁻ u in B, E u := by rw [lintegral_add_left hEm, ← h1, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

/-- Restriction to small displacements of a reference configuration. -/
lemma cell_lower [DecidableEq κ] {D Λ : Set Plane} (hD : MeasurableSet D) {y : κ → Plane}
    (hy : ∀ i, ∀ u ∈ D, y i + u ∈ Λ) (hdis : ∀ i j, i ≠ j → ∀ u ∈ D, ∀ v ∈ D, y i + u ≠ y j + v)
    {g : (κ → Plane) → ℝ≥0∞} (hg : ∀ (σ : Equiv.Perm κ) (x : κ → Plane), g (x ∘ σ) = g x) :
    ((Fintype.card κ).factorial : ℝ≥0∞) * ∫⁻ u in {u : κ → Plane | ∀ i, u i ∈ D}, g (y + u) ≤
      ∫⁻ x in {x : κ → Plane | ∀ i, x i ∈ Λ}, g x := by
  classical
  set A : Equiv.Perm κ → Set (κ → Plane) := fun σ => {x | ∀ i, x (σ i) - y i ∈ D} with hA
  have hAm : ∀ σ, MeasurableSet (A σ) := fun σ => by
    have : A σ = ⋂ i, (fun x : κ → Plane => x (σ i) - y i) ⁻¹' D := by ext x; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply (σ i)).sub_const _) hD
  -- the integral over one of the sets
  have h1 : ∀ σ, ∫⁻ x in A σ, g x = ∫⁻ u in {u : κ → Plane | ∀ i, u i ∈ D}, g (y + u) := fun σ => by
    have e1 : ∫⁻ u in {u : κ → Plane | ∀ i, u i ∈ D}, g (y + u) = ∫⁻ x in A 1, g x := by
      have hp : MeasurePreserving (fun u : κ → Plane => y + u) := measurePreserving_add_left _ _
      have h2 := hp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft y).measurableEmbedding g (A 1)
      rw [← h2]
      congr 2
      ext u
      simp [hA]
    have hp := volume_measurePreserving_piCongrLeft (fun _ : κ => Plane) σ
    have h2 := hp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.piCongrLeft (fun _ : κ => Plane) σ).measurableEmbedding g (A σ)
    have hv : ∀ (x : κ → Plane) (i : κ), (MeasurableEquiv.piCongrLeft (fun _ : κ => Plane) σ) x (σ i) = x i :=
      fun x i => Equiv.piCongrLeft_apply_apply (P := fun _ : κ => Plane) σ x i
    rw [e1, ← h2]
    have e2 : (MeasurableEquiv.piCongrLeft (fun _ : κ => Plane) σ) ⁻¹' A σ = A 1 := by
      ext x
      simp only [hA, Set.mem_preimage, Set.mem_ofPred_eq, hv, Equiv.Perm.coe_one, id]
    rw [e2]
    refine lintegral_congr fun x => ?_
    rw [← hg σ]
    congr 1
    funext i
    exact hv x i
  have hd : (↑(Finset.univ : Finset (Equiv.Perm κ)) : Set (Equiv.Perm κ)).PairwiseDisjoint A := fun σ _ τ _ hne => by
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    ext i
    by_contra hi
    have h3 := hx (σ.symm (τ i))
    rw [Equiv.apply_symm_apply] at h3
    have h4 := hx' i
    have h5 : σ.symm (τ i) ≠ i := fun e => hi (by rw [← e, Equiv.apply_symm_apply, e])
    exact hdis _ _ h5 _ h3 _ h4 (by rw [add_sub_cancel, add_sub_cancel])
  have h6 : ∫⁻ x in ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm κ)), A σ, g x =
      ((Fintype.card κ).factorial : ℝ≥0∞) * ∫⁻ u in {u : κ → Plane | ∀ i, u i ∈ D}, g (y + u) := by
    rw [lintegral_biUnion_finset hd fun σ _ => hAm σ]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  rw [← h6]
  refine lintegral_mono_set (Set.iUnion₂_subset fun σ _ x hx i => ?_)
  have h7 := hy (σ.symm i) _ (hx (σ.symm i))
  rwa [add_sub_cancel, Equiv.apply_symm_apply] at h7

end

end LJ.Low