import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Determinants of positive definite matrices

* `det_add_vecMulVec_le`: rank one updates;
* `log_det_add_log_det_le`: `log det A + log det S ≤ tr (A S) - n`;
* `prod_le_det`: a lower bound by the chain rule (Schur complements).
-/

namespace LJ.Low

open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma posDef_of {M : Matrix n n ℝ} (hs : Mᵀ = M) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hs]) fun x hx => by
    rw [star_trivial]; exact h x hx

lemma PosDef_pos {M : Matrix n n ℝ} (hM : M.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ M *ᵥ x := by
  have := hM.dotProduct_mulVec_pos hx
  rwa [star_trivial] at this

lemma PosDef_symm {M : Matrix n n ℝ} (hM : M.PosDef) : Mᵀ = M := by
  have := hM.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- Rank one updates. -/
theorem det_add_vecMulVec_le {M : Matrix n n ℝ} (hM : M.PosDef) (v : n → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ f : n → ℝ, (v ⬝ᵥ f) ^ 2 ≤ r * (f ⬝ᵥ M *ᵥ f)) :
    (M + vecMulVec v v).det ≤ (1 + r) * M.det := by
  have hdet : 0 < M.det := hM.det_pos
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have h1 : (M + vecMulVec v v).det = M.det * (1 + v ⬝ᵥ M⁻¹ *ᵥ v) := by
    rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hu, det_unique (n := Unit),
      Matrix.mul_assoc]
    rfl
  set f := M⁻¹ *ᵥ v with hf
  have h2 : M *ᵥ f = v := by
    rw [hf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h3 := h f
  rw [h2, dotProduct_comm f v] at h3
  have h4 : v ⬝ᵥ f ≤ r := by
    by_contra hn
    push Not at hn
    nlinarith
  rw [h1, mul_comm]
  gcongr

theorem log_det_le_trace {M : Matrix n n ℝ} (hM : M.PosDef) :
    Real.log M.det ≤ M.trace - Fintype.card n := by
  have hH := hM.isHermitian
  have hpos : ∀ i, 0 < hH.eigenvalues i := hM.eigenvalues_pos
  rw [hH.det_eq_prod_eigenvalues, hH.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun i _ => (hpos i).ne']
  calc ∑ i, Real.log (hH.eigenvalues i) ≤ ∑ i, (hH.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hpos i)
    _ = _ := by simp

open scoped MatrixOrder ComplexOrder in
theorem log_det_add_log_det_le {A S : Matrix n n ℝ} (hA : A.PosDef) (hS : S.PosDef) :
    Real.log A.det + Real.log S.det ≤ (A * S).trace - Fintype.card n := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℝ, S = Bᴴ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
  have hdetS : S.det = B.det * B.det := by
    rw [hB, det_mul, det_conjTranspose, star_trivial]
  have hB0 : B.det ≠ 0 := fun h => by
    have := hS.det_pos
    rw [hdetS, h, mul_zero] at this
    exact lt_irrefl _ this
  have hinj : Function.Injective B.vecMul := by
    intro x y hxy
    have h1 : x ᵥ* B ᵥ* B⁻¹ = y ᵥ* B ᵥ* B⁻¹ := congrArg (· ᵥ* B⁻¹) hxy
    rwa [vecMul_vecMul, vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB0),
      vecMul_one, vecMul_one] at h1
  have h1 : (B * A * Bᴴ).PosDef := hA.mul_mul_conjTranspose_same hinj
  have h2 := log_det_le_trace h1
  have h3 : (B * A * Bᴴ).det = A.det * S.det := by
    rw [det_mul, det_mul, det_conjTranspose, star_trivial, hdetS]; ring
  have h4 : (B * A * Bᴴ).trace = (A * S).trace := by
    rw [hB, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rwa [h3, h4, Real.log_mul hA.det_pos.ne' hS.det_pos.ne'] at h2

/-- Lower bound for a determinant by the chain rule. -/
theorem prod_le_det : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (δ : Fin n → ℝ), S.PosDef →
    (∀ i, 0 ≤ δ i) → (∀ (i : Fin n) (c : Fin n → ℝ), c i = 1 → (∀ j, i < j → c j = 0) →
      δ i ≤ c ⬝ᵥ S *ᵥ c) → ∏ i, δ i ≤ S.det := by
  intro n
  induction n with
  | zero => intro S δ _ _ _; simp
  | succ n ih =>
    intro S δ hS hδ h
    set e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv with he
    have hel : ∀ i, e (Sum.inl i) = Fin.castSucc i := fun i => rfl
    have her : ∀ i, e (Sum.inr i) = Fin.last n := by
      intro i
      rw [he, finSumFinEquiv_apply_right]
      ext; simp [Fin.val_eq_zero]
    set T := S.submatrix e e with hT
    have hTpos : T.PosDef := hS.submatrix e.injective
    have hTdet : T.det = S.det := det_submatrix_equiv_self e S
    set A := T.toBlocks₁₁ with hA
    have hAS : A = S.submatrix Fin.castSucc Fin.castSucc := rfl
    have hApos : A.PosDef := hS.submatrix (Fin.castSucc_injective n)
    have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hApos.det_pos.ne'
    have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAu
    have hAi' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hAu
    let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hAu
    have hblock : T = fromBlocks A T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂ :=
      (fromBlocks_toBlocks T).symm
    set b : Fin n → ℝ := fun i => T.toBlocks₁₂ i 0 with hb
    set u : Fin n → ℝ := -(A⁻¹ *ᵥ b) with hu
    set c : Fin (n + 1) → ℝ := Sum.elim u (fun _ => 1) ∘ e.symm with hc
    have hcl : ∀ i, c (Fin.castSucc i) = u i := by
      intro i
      rw [hc, Function.comp_apply, ← hel, Equiv.symm_apply_apply, Sum.elim_inl]
    have hcr : c (Fin.last n) = 1 := by
      rw [hc, Function.comp_apply, ← her 0, Equiv.symm_apply_apply, Sum.elim_inr]
    have hTsym : Tᵀ = T := PosDef_symm hTpos
    have h21 : ∀ i, T.toBlocks₂₁ 0 i = b i := by
      intro i
      show T (Sum.inr 0) (Sum.inl i) = T (Sum.inl i) (Sum.inr 0)
      exact congrFun (congrFun hTsym (Sum.inl i)) (Sum.inr 0)
    -- the Schur complement is the value of the quadratic form
    have hquad : c ⬝ᵥ S *ᵥ c = T.toBlocks₂₂ 0 0 - b ⬝ᵥ A⁻¹ *ᵥ b := by
      have h1 : c ⬝ᵥ S *ᵥ c = (c ∘ e) ⬝ᵥ T *ᵥ (c ∘ e) := by
        have h0 : (c ∘ e) ∘ e.symm = c := by
          funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
        rw [hT, submatrix_mulVec_equiv, h0]
        exact (Equiv.sum_comp e fun i => c i * (S *ᵥ c) i).symm
      have h2 : c ∘ e = Sum.elim u (fun _ => 1) := by
        rw [hc, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      have h3 : A *ᵥ u = -b := by
        rw [hu, mulVec_neg, mulVec_mulVec, hAi, one_mulVec]
      have h4 : T.toBlocks₁₂ *ᵥ (fun _ => (1 : ℝ)) = b := by
        ext i; simp [mulVec, dotProduct, hb]
      have h5 : (T.toBlocks₂₁ *ᵥ u) 0 = b ⬝ᵥ u := by
        simp only [mulVec, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by rw [h21]
      conv_lhs => rw [h1, h2, hblock, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        sumElim_dotProduct_sumElim, h3, h4, neg_add_cancel, dotProduct_zero, zero_add]
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        one_mul, Pi.add_apply]
      have h6 : (T.toBlocks₂₂ *ᵥ fun _ => (1 : ℝ)) 0 = T.toBlocks₂₂ 0 0 := by
        simp [mulVec, dotProduct]
      rw [h5, h6, hu, dotProduct_neg]
      simp only [dotProduct]
      ring
    have hdet : S.det = A.det * (c ⬝ᵥ S *ᵥ c) := by
      rw [← hTdet, hquad]
      conv_lhs => rw [hblock, det_fromBlocks₁₁]
      congr 1
      rw [det_unique, Matrix.sub_apply, Matrix.invOf_eq_nonsing_inv]
      congr 1
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.default_eq_zero, h21]
      rfl
    have h1 := h (Fin.last n) c hcr (fun j hj => absurd (Fin.le_last j) (not_le.mpr hj))
    have h2 := ih A (fun i => δ (Fin.castSucc i)) hApos (fun i => hδ _) (by
      intro i c' hc' hc'0
      have h3 := h (Fin.castSucc i) (Fin.snoc c' 0) (by rw [Fin.snoc_castSucc]; exact hc') (by
        intro j hj
        induction j using Fin.lastCases with
        | last => rw [Fin.snoc_last]
        | cast j => rw [Fin.snoc_castSucc]; exact hc'0 j (Fin.castSucc_lt_castSucc_iff.mp hj))
      refine h3.trans (le_of_eq ?_)
      simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        zero_mul, mul_zero, add_zero]
      rfl)
    rw [Fin.prod_univ_castSucc, hdet]
    exact mul_le_mul h2 h1 (hδ _) hApos.det_pos.le

end LJ.Low
