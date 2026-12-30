import Order.ForceData
import Orient.Vib.Mod.Average

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete FinVol

theorem item_cut {M k : ℕ} {a : Params} {x L A : ℝ} {U : Correction} (m : Margin a x)
    (reg : Regular a.η L U) (ha : 0 ≤ A) (i : Sites M)
    (bound : ∀ u v : Field M, ∃ b ∈ listSites (listRadius a) k,
      |D₂ (item a U x k i) u v v| ≤ A*‖relative i v b‖^2)
    (X Y : Field M) (ζ : Sites M → ℝ) {r B : ℝ} (hr : 0 < r) (hb : 0 ≤ B)
    (h : ∀ b ∈ listSites (listRadius a) k, ∀ j, j = translation
      (Nat.zero_lt_of_lt i.1.isLt) b i → |ζ j-ζ i| ≤ r ∧ ‖X j-Y j‖ ≤ B) :
    let H := avgH (item a U x k i) X Y
    let W := X-Y
    H (ζ • W) (ζ • W) ≤ H W (ζ • ζ • W) + 16*A*r^2*B^2 := by
  intro H W
  have sm : ContDiff ℝ 2 (item a U x k i) := (correction_smooth m reg k i).of_le (by norm_num)
  have sym (u v) : H u v = H v u := avgH_symm sm X Y u v
  let hm := Nat.zero_lt_of_lt i.1.isLt
  let S := listSites (listRadius a) k
  have diag (u : Field M) (R : ℝ) (hu : ∀ b ∈ S, ‖u (translation hm b i)‖ ≤ R) :
      |H u u| ≤ A*(2*R)^2 := by
    have center := hu 0 (mem_insert_self ..)
    rw [show translation hm 0 i = i from (torus hm 0).zero i] at center
    rw [abs_le]
    apply avgH_bounds sm
    intro t _
    obtain ⟨b,mb,est⟩ := bound (line X Y t) u
    have rel : ‖relative i u b‖ ≤ 2*R := by
      rw [relative,reindex hm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hu b mb) center)
    exact abs_le.mp (est.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) rel 2) ha))
  -- Subtract the value of the cutoff at the list centre before estimating the error.
  let D := ζ • W - ζ i • W
  let T := ζ • ζ • W - (2*ζ i) • (ζ • W) + (ζ i)^2 • W
  have error : H (ζ • W) (ζ • W) - H W (ζ • ζ • W) = H D D - H W T := by
    simp only [D,T,map_add,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
      sym (ζ • W) W]
    ring
  have dval (j) : D j = (ζ j-ζ i) • W j := by
    change ζ j • W j - ζ i • W j = _
    rw [sub_smul]
  have tval (j) : T j = (ζ j-ζ i)^2 • W j := by
    change ζ j • (ζ j • W j) - (2*ζ i) • (ζ j • W j) + (ζ i)^2 • W j = _
    module
  let U₁ := r • W
  let U₂ := r⁻¹ • T
  have sizes (b) (mb : b ∈ S) :
      let j := translation hm b i
      ‖D j‖ ≤ r*B ∧ ‖U₁ j‖ ≤ r*B ∧ ‖U₂ j‖ ≤ r*B := by
    intro j
    obtain ⟨osc,big⟩ := h b mb j rfl
    change ‖W j‖ ≤ B at big
    refine ⟨?_,?_,?_⟩
    · rw [dval,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul osc big (norm_nonneg _) hr.le
    · change ‖r • W j‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left big hr.le
    change ‖r⁻¹ • T j‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,
      tval,norm_smul,Real.norm_eq_abs,abs_pow,← mul_assoc,← pow_two]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) osc 2) big (norm_nonneg _) (sq_nonneg _)
  have pure := diag D (r*B) fun b mb => (sizes b mb).1
  have plus := diag (U₁+U₂) (r*B+r*B) fun b mb =>
    (norm_add_le _ _).trans (add_le_add (sizes b mb).2.1 (sizes b mb).2.2)
  have minus := diag (U₁-U₂) (r*B+r*B) fun b mb =>
    (norm_sub_le _ _).trans (add_le_add (sizes b mb).2.1 (sizes b mb).2.2)
  have mixed : H U₁ U₂ = H W T := by
    simp only [U₁,U₂,map_smul,smul_apply,smul_eq_mul]
    field_simp
  have pol : H (U₁+U₂) (U₁+U₂) - H (U₁-U₂) (U₁-U₂) = 4 * H W T := by
    simp only [map_add,map_sub,add_apply,sub_apply,sym U₂ U₁,mixed]
    ring
  linarith only [error,pol,(abs_le.mp pure).2,(abs_le.mp plus).1,(abs_le.mp minus).2,
    mul_nonneg ha (pow_nonneg (mul_nonneg hr.le hb) 2)]

end Orient.Vib.Mod
