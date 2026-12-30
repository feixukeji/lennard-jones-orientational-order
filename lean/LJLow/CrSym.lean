import LJLow.CrT

/-!
# Section 11.2. Rotation symmetry of the kernel, the cutoff and the field

The cutoff uses three positive edge directions. A sixty-degree rotation
leaves two of these in the list and changes the third into a reversed edge.
-/

open Set

namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu)

variable {B : Finset Site} {R : ℕ} {ℓ τ : ℝ} {Y : Set Plane} {x : Plane}
  {Φ Ψ : Site → Plane}

lemma rot_bij (hB : ∀ v ∈ B, rot60 v ∈ B) : BijOn rot60 (B : Set Site) B :=
  (B.finite_toSet.injOn_iff_bijOn_of_mapsTo (fun v hv => hB v hv)).mp rot60_inj.injOn

lemma rot_pat_bij (R : ℕ) : BijOn rot60 (patSet R : Set Site) (patSet R) :=
  rot_bij fun _ hv => rot60_mem.mpr hv

lemma fieldKer_rot (hB : ∀ v ∈ B, rot60 v ∈ B) (v : Site) :
    fieldKer B (rot60 v) = fieldKer B v := by
  let r : Site →+ Site := ⟨⟨rot60, rot60_zero⟩, rot60_add⟩
  let f := AddMonoidAlgebra.mapDomainRingHom ℝ r
  have h : f (meanSq B) = meanSq B := by
    unfold meanSq
    rw [map_sum]
    refine Finset.sum_nbij rot60 hB (rot_bij hB).injOn (rot_bij hB).surjOn fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_nbij rot60 hB (rot_bij hB).injOn (rot_bij hB).surjOn fun b _ => ?_
    unfold f
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_sub]
    rfl
  unfold fieldKer
  generalize (40 : ℕ) = d
  have hk : f ((1 - meanSq B) ^ d) = (1 - meanSq B) ^ d := by
    rw [map_pow, map_sub, map_one, h]
  have inv : ∀ a : AddMonoidAlgebra ℝ Site, f a = a → a.coeff (rot60 v) = a.coeff v := by
    intro a ha
    conv_lhs => rw [← ha]
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
    exact Finsupp.mapDomain_apply_of_injective (show Function.Injective r from rot60_inj) a.coeff v
  exact inv ((1 - meanSq B) ^ d) hk

lemma pattern_rot (h : IsPattern ℓ τ R Y x Φ) : IsPattern ℓ τ R Y x (Φ ∘ rot60) where
  zero := by simp [rot60_zero, h.zero]
  mem := fun _ hv => h.mem _ (rot60_mem.mpr hv)
  inj := h.inj.comp rot60_inj.injOn (rot_pat_bij R).mapsTo
  near := by
    intro v hv k hk
    have hh := rot60_mem.mpr hk
    rw [rot60_add, rot60_eu] at hh
    simpa only [Function.comp_apply, rot60_add, rot60_eu] using h.near _ (rot60_mem.mpr hv) _ hh
  orient := by
    intro v hv k hk hk'
    have hh := rot60_mem.mpr hk
    have hh' := rot60_mem.mpr hk'
    rw [rot60_add, rot60_eu] at hh hh'
    simpa only [Function.comp_apply, rot60_add, rot60_eu] using h.orient _ (rot60_mem.mpr hv) _ hh hh'
  sep := fun _ hv => h.sep _ (rot60_mem.mpr hv)

private noncomputable def edgeCut (θ : ℝ → ℝ) (ℓ τ : ℝ) (R : ℕ)
    (Φ : Site → Plane) (v : Site) (k : Fin 6) : ℝ :=
  if v + eu k ∈ patSet R then θ ((‖Φ (v + eu k) - Φ v‖ ^ 2 / ℓ ^ 2 - 1) / τ) else 1

private lemma edgeCut_reverse (θ : ℝ → ℝ) (ℓ τ : ℝ) (R : ℕ) (Φ : Site → Plane) :
    ∏ v ∈ patSet R, edgeCut θ ℓ τ R Φ v 3 = ∏ v ∈ patSet R, edgeCut θ ℓ τ R Φ v 0 := by
  unfold edgeCut
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have he : eu 3 = -eu 0 := by decide
  simp only [he, ← sub_eq_add_neg]
  refine Finset.prod_nbij (fun v => v - eu 0) ?_ (fun _ _ _ _ h => sub_left_injective h) ?_ ?_
  · intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨h2, by simpa⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
    exact ⟨v + eu 0, Finset.mem_filter.mpr ⟨h2, by simpa⟩, add_sub_cancel_right _ _⟩
  · intro v _
    rw [sub_add_cancel, norm_sub_rev]

lemma patCut_rot (θ₀ θ₁ : ℝ → ℝ) (ℓ τ : ℝ) (R : ℕ) (Y : Set Plane) (Φ : Site → Plane) :
    patCut θ₀ θ₁ ℓ τ R Y (Φ ∘ rot60) = patCut θ₀ θ₁ ℓ τ R Y Φ := by
  have hr := rot_pat_bij R
  have reindex : ∀ f : Site → ℝ, ∏ v ∈ patSet R, f (rot60 v) = ∏ v ∈ patSet R, f v :=
    fun f => Finset.prod_nbij rot60 (fun _ h => rot60_mem.mpr h) hr.injOn hr.surjOn (fun _ _ => rfl)
  have turn : ∀ k : Fin 6, ∏ v ∈ patSet R, edgeCut θ₀ ℓ τ R (Φ ∘ rot60) v k =
      ∏ v ∈ patSet R, edgeCut θ₀ ℓ τ R Φ v (k + 1) := by
    intro k
    rw [← reindex (fun v => edgeCut θ₀ ℓ τ R Φ v (k + 1))]
    refine Finset.prod_congr rfl fun v _ => ?_
    unfold edgeCut
    simp only [Function.comp_apply, ← rot60_eu, ← rot60_add, rot60_mem]
  unfold patCut
  congr 1
  · change (∏ v ∈ patSet R, ∏ k ∈ ({0, 1, 2} : Finset (Fin 6)), edgeCut θ₀ ℓ τ R (Φ ∘ rot60) v k) =
      ∏ v ∈ patSet R, ∏ k ∈ ({0, 1, 2} : Finset (Fin 6)), edgeCut θ₀ ℓ τ R Φ v k
    rw [Finset.prod_comm, Finset.prod_comm (s := patSet R)]
    simp only [Finset.prod_insert (show (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6)) by decide),
      Finset.prod_insert (show (1 : Fin 6) ∉ ({2} : Finset (Fin 6)) by decide),
      Finset.prod_singleton, turn, zero_add, show (1 : Fin 6) + 1 = 2 by rfl,
      show (2 : Fin 6) + 1 = 3 by rfl, edgeCut_reverse]
    ac_rfl
  · exact reindex (fun v => ∏ᶠ y ∈ Y \ {Φ v}, θ₁ (‖y - Φ v‖ / ℓ))

lemma patVal_rot (hB : ∀ v ∈ B, rot60 v ∈ B) (θ₀ θ₁ : ℝ → ℝ) (ℓ τ : ℝ) (R : ℕ)
    (Y : Set Plane) (Φ : Site → Plane) :
    patVal θ₀ θ₁ B ℓ τ R Y (Φ ∘ rot60) = patVal θ₀ θ₁ B ℓ τ R Y Φ := by
  unfold patVal
  rw [patCut_rot]
  congr 1
  refine Finset.sum_nbij rot60 (fun _ h => rot60_mem.mpr h) (rot_pat_bij R).injOn
    (rot_pat_bij R).surjOn fun v _ => ?_
  rw [fieldKer_rot hB]; rfl

lemma patVal_congr (h : ∀ v ∈ patSet R, Φ v = Ψ v) (θ₀ θ₁ : ℝ → ℝ)
    (B : Finset Site) (ℓ τ : ℝ) (Y : Set Plane) :
    patVal θ₀ θ₁ B ℓ τ R Y Φ = patVal θ₀ θ₁ B ℓ τ R Y Ψ := by
  unfold patVal patCut
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun v hv => Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [h v hv, h _ hk]
      · rfl
    · exact Finset.prod_congr rfl fun v hv => by rw [h v hv]
  · exact Finset.sum_congr rfl fun v hv => by rw [h v hv]

end LJ.Low
