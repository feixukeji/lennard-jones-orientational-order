import Orient.Vib.Mod.Line

/-! Majorize a product by the product of second-order Taylor
polynomials with absolute coefficients, at a single positive radius. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Mod

private def taylorBound (r x d e : ℝ) := |x| + r*|d| + r^2*|e|/2

private lemma taylorBound_mul {r : ℝ} (hr : 0 ≤ r) (x d e y b k : ℝ) :
    taylorBound r (x*y) (d*y+x*b) (e*y+2*d*b+x*k) ≤
      taylorBound r x d e * taylorBound r y b k := by
  unfold taylorBound
  have first := abs_add_le (d*y) (x*b)
  have second := (abs_add_le (e*y+2*d*b) (x*k)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left first hr))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left second (sq_nonneg r))
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  -- The product on the right also has nonnegative cubic and quartic terms.
  have tail : 0 ≤ r^3 * (|d| * |k| + |e| * |b|)/2 + r^4 * |e| * |k|/4 := by positivity
  linarith only [tail]

private lemma taylorBound_factor {x d e N L : ℝ} (hn : 0 < N) (hl : 0 < L)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : |d| ≤ L*(1-x+N⁻¹)) (he : |e| ≤ L^2*(1-x+N⁻¹)) :
    taylorBound (1/(2*L)) x d e ≤ exp N⁻¹ := by
  have first : 1/(2*L)*|d| ≤ (1-x+N⁻¹)/2 := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1/(2*L))).trans_eq ?_
    field_simp
  have second : (1/(2*L))^2*|e|/2 ≤ (1-x+N⁻¹)/8 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg (1/(2*L))))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    field_simp
    ring
  rw [taylorBound, abs_of_nonneg hx]
  linarith only [first, second, hx', inv_pos.mpr hn, add_one_le_exp N⁻¹]

theorem line_product {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) {N L : ℝ}
    (hn : 1 ≤ N) (hc : (S.card:ℝ) ≤ N) (hl : 0 < L)
    (h : ∀ i ∈ S, 0 ≤ f i 0 ∧ f i 0 ≤ 1 ∧ ∃ d e, Line (f i) d e ∧
      |d| ≤ L*(1-f i 0+N⁻¹) ∧ |e| ≤ L^2*(1-f i 0+N⁻¹)) :
    ∃ d e, Line (fun t => ∏ i ∈ S, f i t) d e ∧
      |d| ≤ 2*exp 1*L ∧ |e| ≤ 8*exp 1*L^2 := by
  have hn' : 0 < N := zero_lt_one.trans_le hn
  let r := 1/(2*L)
  have hr : 0 < r := by unfold r; positivity
  have bound (T : Finset ι) (sub : T ⊆ S) :
      ∃ d e, Line (fun t => ∏ i ∈ T, f i t) d e ∧
        taylorBound r (∏ i ∈ T, f i 0) d e ≤ exp (T.card/N) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨0, 0, ?_, ?_⟩
      · simpa only [prod_empty] using Line.const 1
      · simp [taylorBound]
    | @insert i T hi ih =>
      obtain ⟨x, y, d, e, li, hd, he⟩ := h i (sub (mem_insert_self _ _))
      obtain ⟨b, k, lt, ht⟩ := ih (fun _ m => sub (mem_insert_of_mem m))
      have a := taylorBound_factor hn' hl x y hd he
      simp only [prod_insert hi]
      refine ⟨_, _, li.mul lt, (taylorBound_mul hr.le _ _ _ _ _ _).trans ?_⟩
      refine (mul_le_mul a ht (by unfold taylorBound; positivity) (exp_pos _).le).trans_eq ?_
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm (T.card:ℝ),
        add_div, one_div, exp_add]
  obtain ⟨d, e, line, t⟩ := bound S (Finset.Subset.refl _)
  have total := t.trans (exp_le_exp.mpr ((div_le_one hn').mpr hc))
  unfold taylorBound at total
  have a : r*|d| ≤ exp 1 := by
    linarith only [total, abs_nonneg (∏ i ∈ S, f i 0), show 0 ≤ r^2*|e| by positivity]
  have b : r^2*|e|/2 ≤ exp 1 := by
    linarith only [total, abs_nonneg (∏ i ∈ S, f i 0), show 0 ≤ r*|d| by positivity]
  unfold r at a b
  field_simp at a b
  exact ⟨d, e, line, by linarith only [a], by linarith only [b]⟩

end Orient.Vib.Mod
