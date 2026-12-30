import LJLow.CrBlockEnergy
import LJLow.Fund

/-! # Counting interior squares by the exact area of a lattice cell -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace LJ.Low.Index
open LJ LowStatement
variable {ℓ β M : ℝ} {S : Finset Site} {Q : Finset Plane}

theorem cell_area (hl : 0 < ℓ) :
    volume (cell0 ℓ) ≤ ENNReal.ofReal (Real.sqrt 3 / 2 * ℓ ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![ℓ, ℓ/2; 0, Real.sqrt 3 / 2 * ℓ]
  let I : Set (Fin 2 → ℝ) := univ.pi fun _ => Ico (-1/2 : ℝ) (1/2)
  have h1 : cell0 ℓ ⊆ (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹' (Matrix.toLin' A '' I) := by
    intro x hx
    refine ⟨![c1 ℓ x, c2 ℓ x], ?_, ?_⟩
    · intro i _
      fin_cases i
      · exact hx.1
      · exact hx.2
    · have hs : Real.sqrt 3 ≠ 0 := by positivity
      funext i
      fin_cases i <;> simp [A,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,c1,c2] <;>
        field_simp
      ring
  have h2 := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_equiv
    (f := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) (Matrix.toLin' A '' I)
  refine (measure_mono h1).trans_eq (h2.trans ?_)
  have hd : A.det = Real.sqrt 3 / 2 * ℓ ^ 2 := by unfold A; rw [Matrix.det_fin_two_of]; ring
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin',hd,abs_of_pos (by positivity)]
  unfold I
  rw [Real.volume_pi_Ico]
  norm_num

lemma volume_fund_exact_le (hl : 0 < ℓ) (S : Finset Site) :
    volume (fundD ℓ S) ≤ ENNReal.ofReal (S.card * (Real.sqrt 3 / 2 * ℓ ^ 2)) := by
  have h : fundD ℓ S ⊆ ⋃ s ∈ S, (fun z => z - triPoint ℓ s) ⁻¹' cell0 ℓ := by
    rintro z ⟨s,hs,hz⟩
    exact mem_iUnion₂.mpr ⟨s,hs,hz⟩
  refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine le_trans (b := ∑ _s ∈ S, ENNReal.ofReal (Real.sqrt 3 / 2 * ℓ ^ 2))
    (Finset.sum_le_sum fun s _ => ?_) (le_of_eq ?_)
  · simp only [sub_eq_add_neg,measure_preimage_add_right]
    exact cell_area hl
  · rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg S.card),ENNReal.ofReal_natCast]

theorem boxes_size (hl : 0 < ℓ) (hm : 0 < M)
    (hd : (Q : Set Plane).PairwiseDisjoint fun q => Sq q M)
    (ha : ∀ q ∈ Q, ∀ z ∈ Sq q M, ∀ p ∉ S, 4 * ℓ ≤ ‖z - triPoint ℓ p‖) :
    (Q.card : ℝ) * (rhoL ℓ * M ^ 2) ≤ S.card := by
  have h : (⋃ q ∈ Q, Sq q M) ⊆ fundD ℓ S := by
    intro z hz
    obtain ⟨q,hq,hz'⟩ := mem_iUnion₂.mp hz
    obtain ⟨p,hp,_⟩ := cell0_unique hl z
    exact ⟨p,by_contra fun hn => by linarith [ha q hq z hz' p hn,cell0_norm hl hp],hp⟩
  have h1 := (measure_mono h).trans (volume_fund_exact_le hl S)
  rw [measure_biUnion_finset hd (fun q _ => measurableSet_Sq q M)] at h1
  simp only [volume_Sq _ hm.le,Finset.sum_const,nsmul_eq_mul] at h1
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  unfold rhoL
  field_simp
  linarith

end LJ.Low.Index
