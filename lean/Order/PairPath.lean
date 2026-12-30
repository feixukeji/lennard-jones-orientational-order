import Order.EdgeBudget

noncomputable section
open LJ LJ.Local Real Finset MeasureTheory
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

private lemma spoke_path {M : ℕ} (i : Sites M) (v : Lattice) :
    ∃ l ≤ hd v, ∃ path : Fin l → Sites M × Fin 6, ∀ u : Field M,
      relative i u v = ∑ j, relative (path j).1 u (eu (path j).2) := by
  have hm := Nat.zero_lt_of_lt i.1.isLt
  generalize h : hd v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases n with
    | zero =>
      have zero : v = 0 := by
        unfold hd at h
        exact Prod.ext (by change v.1 = 0; omega) (by change v.2 = 0; omega)
      refine ⟨0, le_rfl, Fin.elim0, fun u => ?_⟩
      simp [zero, relative, at_zero]
    | succ n =>
      obtain ⟨k, hk⟩ := hd_step h
      let w := v - eu k
      obtain ⟨l, hl, path, sum⟩ := ih (hd w) (Nat.lt_succ_of_le hk) w rfl
      refine ⟨l+1, Nat.succ_le_succ (hl.trans hk),
        Fin.cons (translation hm w i, k) path, fun u => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← sum]
      have step : relative (translation hm w i) u (eu k) =
          periodic u i (w + eu k) - periodic u i w := by
        rw [relative, periodic_comp, reindex hm u i w]
        rfl
      rw [step, show w + eu k = v from sub_add_cancel _ _]
      exact (sub_add_sub_cancel _ _ _).symm

theorem Valid.relative_budget {a : Params} {U : Correction} {x c C t : ℝ} {M : ℕ}
    (p : Valid a U x c C M) (top n : ℕ) (ht : 0 < t) (i : Sites M) (v : Lattice) :
    Budget (measure (regularBase a U top x n) t)
      (fun z : Vec (dim M) => ‖relative i ((pack M).symm z) v‖^2)
      (32/c * ‖pt v‖^2) := by
  obtain ⟨l, hl, path, path_sum⟩ := spoke_path i v
  let step (j : Fin l) (z : Vec (dim M)) :=
    relative (path j).1 ((pack M).symm z) (eu (path j).2)
  have each (j : Fin l) : Budget (measure (regularBase a U top x n) t)
      (fun z => ‖step j z‖^2) (2*(1/c)) :=
    p.spoke_budget top n ht (path j).1 (path j).2
  have total := (Budget.sum (s := univ) fun j _ => each j).mul (Nat.cast_nonneg (α := ℝ) l)
  have length : (l:ℝ) ≤ 2 * ‖pt v‖ := by
    have h := hd_le_norm_ev v
    unfold ev at h
    rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at h
    have geom : √3 / 2 * hd v ≤ ‖pt v‖ := by
      apply le_of_mul_le_mul_left _ aLJ_pos
      linarith only [h]
    have root : 1 ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
    refine (Nat.cast_le.mpr hl).trans ?_
    linarith only [geom, mul_le_mul_of_nonneg_right root (Nat.cast_nonneg (α := ℝ) (hd v))]
  have price : (l:ℝ) * (∑ _j : Fin l, 2*(1/c)) ≤ 32/c * ‖pt v‖^2 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc := p.forms.lo
    field_simp
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) length 2, sq_nonneg ‖pt v‖]
  have bound (z : Vec (dim M)) : ‖relative i ((pack M).symm z) v‖^2 ≤
      (l:ℝ) * ∑ j, ‖step j z‖^2 := by
    rw [path_sum]
    simpa only [card_univ, Fintype.card_fin, step] using sum_square univ (fun j => step j z)
  refine (total.mono price).major ?_ bound
  have cont : Continuous (fun z : Vec (dim M) => relative i ((pack M).symm z) v) :=
    (relative_smooth i v).continuous.comp (pack M).symm.continuous
  exact total.1.mono_nonneg (cont.norm.pow 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall bound)

end Orient.Vib.Mod
