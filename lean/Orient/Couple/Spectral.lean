import Orient.Couple.Determinant
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {D : EndL d}

private lemma factor_prod (hs : D.toLinearMap.IsSymmetric) (hd : ‖D‖ ≤ 1) :
    ∃ vals : Fin d → ℝ, (∀ i, |vals i| ≤ 1) ∧ ∀ s : ℝ, |s| ≤ 1 →
      factor (s • D) = ∏ i, (1 + s * vals i) := by
  have hn : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  let b := hs.eigenvectorBasis hn
  let l := hs.eigenvalues hn
  have he (i : Fin d) : D (b i) = l i • b i := by
    simpa only [RCLike.ofReal_real_eq_id,id] using! hs.apply_eigenvectorBasis hn i
  have hl (i) : |l i| ≤ 1 := by
    have h := D.le_opNorm (b i)
    rw [he,norm_smul,b.norm_eq_one,Real.norm_eq_abs,mul_one,mul_one] at h
    exact h.trans hd
  refine ⟨l,hl,fun s hs' => ?_⟩
  let M := (ContinuousLinearMap.id ℝ (Vec d) + s • D).toLinearMap
  have hM (i : Fin d) : M (b i) = (1+s*l i) • b i := by
    change b i + s • D (b i) = _
    rw [he, add_smul, one_smul, mul_smul]
  have hdiag : LinearMap.toMatrix b.toBasis b.toBasis M =
      Matrix.diagonal (fun i => 1 + s*l i) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hM, map_smul,
      Matrix.diagonal_apply]
    change (1+s*l j) * b.toBasis.repr (b.toBasis j) i = _
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  change |LinearMap.det M| = _
  rw [← LinearMap.det_toMatrix b.toBasis, hdiag, Matrix.det_diagonal, abs_of_nonneg]
  apply Finset.prod_nonneg
  intro i _
  have h : |s * l i| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans (hl _)
  linarith [(abs_le.mp h).1]

theorem factor_log (hs : D.toLinearMap.IsSymmetric) (hd : ‖D‖ ≤ 1)
    (hp : 0 < factor D) (hm : 0 < factor (-D)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*Real.log (factor D) + t*Real.log (factor (-D)) ≤
      Real.log (factor ((1-2*t) • D)) := by
  obtain ⟨l,hl,he⟩ := factor_prod hs hd
  have h₁ : factor D = ∏ i, (1+l i) := by simpa using he 1 (by norm_num)
  have h₂ : factor (-D) = ∏ i, (1-l i) := by
    have hu := he (-1) (by norm_num)
    rw [show (-1:ℝ) • D = -D by ext x; simp [smul_apply, neg_smul]] at hu
    simpa [sub_eq_add_neg] using hu
  rw [h₁] at hp
  rw [h₂] at hm
  have ha (i) : 0 < 1+l i := by
    have h : 1+l i ≠ 0 := (Finset.prod_ne_zero_iff.mp hp.ne') _ (Finset.mem_univ i)
    exact lt_of_le_of_ne (by linarith [(abs_le.mp (hl i)).1]) h.symm
  have hb (i) : 0 < 1-l i := by
    have h : 1-l i ≠ 0 := (Finset.prod_ne_zero_iff.mp hm.ne') _ (Finset.mem_univ i)
    exact lt_of_le_of_ne (by linarith [(abs_le.mp (hl i)).2]) h.symm
  have heq (i) : 1 + (1-2*t)*l i = (1-t)*(1+l i) + t*(1-l i) := by ring
  have hpos (i) : 0 < 1 + (1-2*t)*l i := by
    rw [heq]
    rcases ht.1.eq_or_lt with ht'|ht'
    · rw [← ht']; simpa using ha i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ha i).le) (mul_pos ht' (hb i))
  rw [h₁,h₂,he _ (abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])),
    Real.log_prod (fun i _ => (ha i).ne'), Real.log_prod (fun i _ => (hb i).ne'),
    Real.log_prod (fun i _ => (hpos i).ne'), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [heq]
  exact strictConcaveOn_log_Ioi.concaveOn.2 (ha i) (hb i)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end Orient.Couple
