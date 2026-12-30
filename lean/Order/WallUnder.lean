import Orient.Vib.Mod.Walls

noncomputable section
open Real Set
open scoped ENNReal
namespace Orient.Vib.FinVol.Radial

private lemma rise {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : f x ≤ f y := by
  rcases hxy.eq_or_lt with rfl | lt
  · exact le_rfl
  choose! D hd nn using h
  obtain ⟨t,ht,slope⟩ := exists_hasDerivAt_eq_slope f D lt
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  have pos := nn t (Ioo_subset_Icc_self ht)
  rwa [slope, le_div_iff₀ (sub_pos.mpr lt), zero_mul, sub_nonneg] at pos

private lemma rate_deriv {x : ℝ} (h : 1/2 < x) (e : x < 1) :
    HasDerivAt rate (-6/(x-1/2)^3 + 8/(1-x)^2) x := by
  have p := (sub_pos.mpr h).ne'
  have v := (sub_pos.mpr e).ne'
  have a := (hasDerivAt_const x (3:ℝ)).div
    (((hasDerivAt_id' x).sub_const (1/2:ℝ)).pow 2) (pow_ne_zero _ p)
  have b := (hasDerivAt_const x (8:ℝ)).div ((hasDerivAt_id' x).const_sub (1:ℝ)) v
  convert! a.add b using 1
  simp only [Pi.pow_apply]
  generalize x-1/2 = z at p ⊢
  generalize 1-x = u at v ⊢
  field_simp
  ring

private lemma rate_slope_le {x y : ℝ} (hx : 1/2 < x) (hxy : x ≤ y) (hy : y < 1) :
    -6/(x-1/2)^3 + 8/(1-x)^2 ≤ -6/(y-1/2)^3 + 8/(1-y)^2 := by
  have left := sub_pos.mpr hx
  have right := sub_pos.mpr hy
  rw [neg_div, neg_div]
  gcongr

private lemma second_le {x y : ℝ} (hx : 8/9 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    deriv (deriv raw) x ≤ deriv (deriv raw) y := by
  have half : 1/2 < x := by linarith
  have top := hxy.trans_lt hy
  have slope : 0 ≤ -6/(x-1/2)^3 + 8/(1-x)^2 :=
    le_trans (by norm_num) (rate_slope_le (by norm_num) hx top)
  have rates : rate x ≤ rate y := by
    refine rise hxy fun t ht => ?_
    have lt := ht.2.trans_lt hy
    exact ⟨_, rate_deriv (half.trans_le ht.1) lt, slope.trans (rate_slope_le half ht.1 lt)⟩
  have values : raw x ≤ raw y :=
    rise hxy fun t ht => ⟨_, first (ht.2.trans_lt hy), first_nonneg (ht.2.trans_lt hy)⟩
  have pos : 0 ≤ rate x := by
    have := sub_pos.mpr top
    unfold rate
    positivity
  rw [second_eq half top, second_eq (half.trans_le hxy) hy]
  exact mul_le_mul values (add_le_add (pow_le_pow_left₀ pos rates 2) (rate_slope_le half hxy hy))
    (add_nonneg (sq_nonneg _) slope) (raw_nonneg _)

private lemma cut_le_raw {c x : ℝ} (hc : 8/9 ≤ c) (hx : x < 1) : cut c x ≤ raw x := by
  rcases le_or_gt x c with le | lt
  · rw [cut, ite_eq_left le]
  have top := lt.trans hx
  have gap (y) (hy : y ∈ Icc c x) : 0 ≤ deriv raw y - force c y := by
    have start : deriv raw c - force c c = 0 := by rw [force, ite_eq_left le_rfl, sub_self]
    refine start.symm.trans_le (rise (f := fun t => deriv raw t - force c t) hy.1 ?_)
    intro t ht
    have upper := (ht.2.trans hy.2).trans_lt hx
    refine ⟨_, (second upper).sub (force_deriv top t), ?_⟩
    rw [min_eq_right ht.1]
    exact sub_nonneg.mpr (second_le hc ht.1 upper)
  have start : raw c - cut c c = 0 := by rw [cut, ite_eq_left le_rfl, sub_self]
  exact sub_nonneg.mp (start.symm.trans_le (rise (f := fun t => raw t - cut c t) lt.le
    fun t ht => ⟨_, (first (ht.2.trans_lt hx)).sub (cut_deriv top t), gap t ht⟩))

theorem cut_le_wall (n : ℕ) (x : ℝ) : ENNReal.ofReal (cut (join n) x) ≤ wall x := by
  have bound : 8/9 ≤ join n := by
    unfold join
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 9)
      (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
    linarith
  rcases le_or_gt x (1/2) with h | h
  · rw [wall, ite_eq_left h, cut, ite_eq_left (by linarith : x ≤ join n), flat h,
      ENNReal.ofReal_zero]
  rw [wall, ite_eq_right h.not_ge]
  rcases lt_or_ge x 1 with hx | hx
  · rw [ite_eq_left hx, ← formula h]
    exact ENNReal.ofReal_le_ofReal (cut_le_raw bound hx)
  rw [ite_eq_right hx.not_gt]
  exact le_top

end Orient.Vib.FinVol.Radial
