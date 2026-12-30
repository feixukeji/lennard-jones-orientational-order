import Order.ItemOrigin

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

private lemma item_mixed {M : ℕ} {F : Field M → ℝ} (sm : ContDiff ℝ 2 F)
    {A R T : ℝ} (ha : 0 ≤ A) (hr : 0 < R) (ht : 0 < T)
    (i : Sites M) (S : Finset Lattice) (w z v : Field M)
    (bound : ∀ u, ∃ d ∈ S, |D₂ F w u u| ≤ A*‖relative i u d‖^2)
    (left : ∀ d ∈ S, ‖relative i z d‖ ≤ R) (right : ∀ d ∈ S, ‖relative i v d‖ ≤ T) :
    |D₂ F w z v| ≤ 2*A*R*T := by
  let a := R⁻¹ • z
  let b := T⁻¹ • v
  have unit {r : ℝ} (pos : 0 < r) {u : Field M} {d : Lattice} (h : ‖relative i u d‖ ≤ r) :
      ‖relative i (r⁻¹ • u) d‖ ≤ 1 := by
    rw [relative_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le,
      inv_mul_le_iff₀ pos, mul_one]
    exact h
  have diag (s : ℝ) (hs : |s| = 1) : |D₂ F w (a+s • b) (a+s • b)| ≤ A*2^2 := by
    obtain ⟨d, hd, e⟩ := bound (a+s • b)
    refine e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) ha)
    rw [relative_line]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    exact (add_le_add (unit hr (left d hd)) (unit ht (right d hd))).trans_eq (by norm_num)
  have plus : |D₂ F w (a+b) (a+b)| ≤ A*2^2 := by simpa using diag 1 (by norm_num)
  have minus : |D₂ F w (a-b) (a-b)| ≤ A*2^2 := by
    simpa only [neg_one_smul, sub_eq_add_neg] using diag (-1) (by norm_num)
  have sym : D₂ F w b a = D₂ F w a b := sm.contDiffAt.isSymmSndFDerivAt (by simp) b a
  have pol : D₂ F w (a+b) (a+b) - D₂ F w (a-b) (a-b) = 4 * D₂ F w a b := by
    simp only [map_add, map_sub, add_apply, sub_apply, sym]
    ring
  have e := (abs_sub _ _).trans (add_le_add plus minus)
  rw [pol, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at e
  have small : |D₂ F w a b| ≤ 2*A := by linarith only [e]
  simp only [a, b, map_smul, smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hr), abs_of_pos (inv_pos.mpr ht)] at small
  rw [inv_mul_le_iff₀ ht, inv_mul_le_iff₀ hr] at small
  exact small.trans_eq (by ring)

theorem item_force {a : Params} {U : Correction} {x L A : ℝ} {M k : ℕ}
    (m : Margin a x) (reg : Regular a.η L U) (ha : 0 ≤ A)
    (i : Sites M) (bound : ∀ u v : Field M, ∃ d ∈ insert 0 (offsets (listRadius a*2^k)),
      |D₂ (item a U x k i) u v v| ≤ A*‖relative i v d‖^2)
    (z v : Field M) (R T : ℝ) (hr : 0 < R) (ht : 0 < T)
    (left : ∀ d ∈ insert 0 (offsets (listRadius a*2^k)), ‖relative i z d‖ ≤ R)
    (right : ∀ d ∈ insert 0 (offsets (listRadius a*2^k)), ‖relative i v d‖ ≤ T) :
    |fderiv ℝ (item a U x k i) z v| ≤ 2*A*R*T := by
  let F := item a U x k i
  have sm : ContDiff ℝ 2 F := (correction_smooth m reg k i).of_le (by norm_num)
  have zero : fderiv ℝ F 0 = 0 := item_origin m reg k i
  let g (t : ℝ) := fderiv ℝ F (t • z) v
  let G (t : ℝ) := D₂ F (t • z) z v
  have der (t : ℝ) : HasDerivAt g (G t) t := by
    have path : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa only [zero_add] using Line.affine (0 : Field M) z t
    have d := ((sm.fderiv_right (m := 1) (by norm_num)).differentiable_one
      (t • z)).hasFDerivAt.comp_hasDerivAt t path
    simpa only [map_zero, add_zero] using! d.clm_apply (hasDerivAt_const t v)
  obtain ⟨t, _, eq⟩ := exists_hasDerivAt_eq_slope g G zero_lt_one
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
  have at_t : D₂ F (t • z) z v = fderiv ℝ F z v := by simpa [G, g, zero] using eq
  exact (congrArg abs at_t.symm).trans_le (item_mixed sm ha hr ht i _ (t • z) z v
    (bound _) left right)

end Orient.Vib.Mod
