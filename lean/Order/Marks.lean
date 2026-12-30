import Orient.Squares
import Orient.Select
import Orient.Rotation

open MeasureTheory LJ LJ.Local Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Orient

section
open Set
variable {ℓ q : ℝ} {b : Config → Plane → ℂ}

private lemma marked_meas (hc : Compatible ℓ q b) : Measurable (marked b 0) := by
  refine complex_sum measurable_id (g := fun S => (Local.square 0 1).indicator (b S))
    (hc.1.indicator (measurable_snd (measurableSet_square 0 1))) fun S =>
    finite_support S (R := 2*1) fun y hy => ?_
  exact mem_closedBall_zero_iff.mp (square_subset_ball_zero _
    (by by_contra hh; exact hy (indicator_of_notMem hh _)))

private lemma marked_local (hc : Compatible ℓ q b) : LocalObs (marked b 0) := by
  obtain ⟨R,hR,hl⟩ := hc.2.2.2.2
  refine ⟨2*1 + R, fun S T he => ?_⟩
  rw [marked, marked, tsum_subtype, tsum_subtype]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ Local.square 0 1
  · have hn := mem_closedBall_zero_iff.mp (square_subset_ball_zero _ hx)
    have e := he x (by linarith)
    by_cases hs : x ∈ S.val
    · rw [indicator_of_mem hs, indicator_of_mem (e.mp hs), indicator_of_mem hx, indicator_of_mem hx]
      exact hl S T x hs fun y hy => he y (by linarith [norm_le_norm_sub_add y x])
    · rw [indicator_of_notMem hs, indicator_of_notMem (mt e.mpr hs)]
  · simp [indicator, hx]

private lemma tr_marked (hc : Compatible ℓ q b) (y : Plane) :
    tr (marked b 0) y = marked b y := by
  funext S
  let e : S.val ≃ (S.shift (-y)).val := Equiv.Set.image _ S.val (add_left_injective (-y))
  rw [tr, marked, marked, ← e.tsum_eq]
  refine tsum_congr fun x => ?_
  change (Local.square 0 1).indicator (b (S.shift (-y))) (x.val + -y) = _
  by_cases hx : x.val ∈ Local.square y 1
  · rw [indicator_of_mem ((shift_tile _ _).mpr hx), indicator_of_mem hx]
    exact hc.2.2.2.1 S x.val (-y) x.property
  · rw [indicator_of_notMem (mt (shift_tile _ _).mp hx), indicator_of_notMem hx]

-- On a good star the difference vanishes; on a bad star the original mark vanishes.
private lemma marked_bound (hc : Compatible ℓ q b) (S : Config) :
    ‖marked b 0 S - h ℓ q 0 S‖ + ‖h ℓ q 0 S‖ ≤ N 0 S := by
  classical
  let B := Local.square 0 1
  have fin : (B ∩ S.val).Finite := (S.2 (2*1)).subset fun _ hx =>
    ⟨hx.2, square_subset_ball_zero _ hx.1⟩
  have sum_eq (g : Plane → ℂ) :
      (∑' x : S.val, B.indicator g x.val) = ∑ x ∈ fin.toFinset, g x := by
    rw [tsum_subtype, tsum_eq_sum (s := fin.toFinset) (by
      intro x hx
      by_cases hs : x ∈ S.val
      · rw [indicator_of_mem hs]
        exact indicator_of_notMem (fun hb => hx (fin.mem_toFinset.mpr ⟨hb,hs⟩)) _
      · exact indicator_of_notMem hs _)]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hb,hs⟩ := fin.mem_toFinset.mp hx
    rw [indicator_of_mem hs, indicator_of_mem hb]
  rw [h_eq, N_square, G, marked, sum_eq, sum_eq, count,
    Config.meas_apply _ (measurableSet_square _ _), Measure.count_apply_finite _ fin,
    ENNReal.toReal_natCast, ← Finset.sum_sub_distrib]
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x hx => ?_).trans (by simp)
  by_cases hg : Good ℓ q S.val x
  · rw [hc.2.2.1 S x hg, sub_self, norm_zero, zero_add]
    exact mark_norm _ _ _ _
  · simp only [mark, ite_eq_right hg, sub_zero, norm_zero, add_zero]
    exact hc.2.1 S x (fin.mem_toFinset.mp hx).2

end

private lemma marked_tail_bound {P : Measure Config} {f g : Config → ℂ} {r : Config → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hr : Integrable r P)
    (hfg : ∀ S, ‖f S - g S‖ + ‖g S‖ ≤ r S) :
    ∀ᵐ S ∂P, ‖P[f | tail] S - P[g | tail] S‖ + ‖P[g | tail] S‖ ≤ P[r | tail] S := by
  have hle := condExp_mono (m := tail) ((hf.sub hg).norm.add hg.norm) hr
    (Eventually.of_forall hfg)
  filter_upwards [norm_condExp_le (μ := P) (m := tail) (f - g),
    norm_condExp_le (μ := P) (m := tail) g, condExp_sub hf hg tail,
    condExp_add (hf.sub hg).norm hg.norm tail, hle] with S h₁ h₂ he ha hS
  rw [he, Pi.sub_apply] at h₁
  exact (add_le_add h₁ h₂).trans (ha.symm.trans_le hS)

private lemma marked_lower {z w : ℂ} {d : ℝ} (h : ‖z - w‖ + ‖w‖ ≤ d) :
    2 * ‖w‖ ≤ d + ‖z‖ := by
  have hw := norm_le_norm_sub_add w z
  rw [norm_sub_rev] at hw
  linarith

private lemma marked_sq {z w : ℂ} {d : ℝ} (h : ‖z - w‖ + ‖w‖ ≤ d) :
    d^2 - ‖z‖^2 ≤ 2 * (d^2 - ‖w‖^2) := by
  nlinarith only [pow_le_pow_left₀ (by positivity) (marked_lower h) 2, sq_nonneg (d - ‖z‖)]

theorem other_marks {m n β μ ℓ q : ℝ} {P : Measure Config}
    (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : LJ.Exp.IsGibbs m n β μ P)
    {b : Config → Plane → ℂ} (hcompat : Compatible ℓ q b) :
    let H := ∫ S, ‖P[h ℓ q 0 | tail] S‖^2 ∂P
    let D := ∫ S, (P[N 0 | tail] S)^2 ∂P
    let d := ∫ S, N 0 S ∂P
    ∃ H' : ℝ,
      Tendsto (fun y => ∫ S, conj (marked b 0 S) * marked b y S ∂P) far (𝓝 (H' : ℂ)) ∧
      H' ≤ D ∧ D - H' ≤ 2 * (D - H) ∧
      d - ‖∫ S, marked b 0 S ∂P‖ ≤ 2 * (d - ‖∫ S, h ℓ q 0 S ∂P‖) := by
  have := hP.prob
  have hn₂ := N_lp hn hm hb hP
  have hg₂ := h_lp hn hm hb hP ℓ q
  have hbound := marked_bound hcompat
  have hf₂ : MemLp (marked b 0) 2 P :=
    hn₂.mono (marked_meas hcompat).aestronglyMeasurable (Eventually.of_forall fun S =>
      ((norm_le_norm_sub_add _ _).trans (hbound S)).trans (le_abs_self _))
  have hf := hf₂.integrable one_le_two
  have hg := hg₂.integrable one_le_two
  have hr := hn₂.integrable one_le_two
  have ht := marked_tail_bound hf hg hr hbound
  have iD := (hn₂.condExp (m := tail) one_le_two).integrable_sq
  have iH := (hg₂.condExp (m := tail) one_le_two).norm.integrable_sq
  have iH' := (hf₂.condExp (m := tail) one_le_two).norm.integrable_sq
  dsimp only
  refine ⟨∫ S, ‖P[marked b 0 | tail] S‖^2 ∂P, ?_, ?_, ?_, ?_⟩
  · simpa only [tr_marked hcompat, RCLike.ofReal_eq_complex_ofReal] using
      corr_limit hn hm hb hP hf₂ (marked_meas hcompat) (marked_local hcompat)
  · exact integral_mono_ae iH' iD (ht.mono fun _ hs =>
      pow_le_pow_left₀ (norm_nonneg _) ((norm_le_norm_sub_add _ _).trans hs) 2)
  · rw [← integral_sub iD iH', ← integral_sub iD iH, ← integral_const_mul]
    exact integral_mono_ae (iD.sub iH') ((iD.sub iH).const_mul _) (ht.mono fun _ hs =>
      marked_sq hs)
  · have hmean : ‖(∫ S, marked b 0 S ∂P) - (∫ S, h ℓ q 0 S ∂P)‖ +
        ‖∫ S, h ℓ q 0 S ∂P‖ ≤ ∫ S, N 0 S ∂P := by
      rw [← integral_sub hf hg]
      refine (add_le_add (norm_integral_le_integral_norm _)
        (norm_integral_le_integral_norm _)).trans ?_
      exact (integral_add (hf.sub hg).norm hg.norm).symm.trans_le
        (integral_mono ((hf.sub hg).norm.add hg.norm) hr hbound)
    linarith only [marked_lower hmean]

end Orient
