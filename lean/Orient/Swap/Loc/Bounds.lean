import Orient.Swap.Uniform

/-! Polynomial bounds in the refill lemma. The size of the exterior and the
period do not enter the estimate for the convolution. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}

lemma radius_ge (n : Numeric a) (j : ℕ) : a.β ≤ (a.R j:ℝ) := by
  have b : 1 ≤ a.β := by linarith [n.big,n.cold]
  have k : 0 < a.B := by have := n.base; omega
  exact (show a.β ≤ a.β^2 by nlinarith).trans ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos k j))))

lemma bit_count (h : 1 ≤ (a.R j:ℝ)) : a.topBit j+1 ≤ a.scale j ∧ a.scale j ≤ a.R j := by
  refine ⟨Nat.lt_two_pow_self,?_⟩
  have b : 1 ≤ (a.R j:ℝ)^(3/4:ℝ) := Real.one_le_rpow h (by norm_num)
  have e : 1 ≤ ⌊(a.R j:ℝ)^(3/4:ℝ)⌋₊ := Nat.le_floor (by simpa)
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega :
    ⌊(a.R j:ℝ)^(3/4:ℝ)⌋₊ ≠ 0))).trans ((Nat.floor_le (zero_le_one.trans b)).trans
      ((Real.rpow_le_rpow_of_exponent_le h (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)))

structure RefillScale (a : Params) : Prop where
  large : 10^10 ≤ a.β
  count : capCount a.η (K₀ a) ≤ a.β
  chem : |a.μ| ≤ a.β
  pair : ∀ r, a.η ≤ r → |Gen.V a.w.m a.w.n r| ≤ a.β

lemma refill_scale (w : Window) : ∀ᶠ a in table w, RefillScale a := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨K,_,hk⟩ := pair_bound w hη
  intro L _ Ct _ ct _
  refine .of_forall fun x => ?_
  filter_upwards [eventually_ge_atTop (10^10:ℝ),eventually_ge_atTop K,
    eventually_ge_atTop (capCount η (30*(1+Gen.spacing w.m w.n))),
    eventually_ge_atTop (-w.lo),eventually_ge_atTop w.hi] with β b k c l u
  intro t ht
  exact ⟨b,c,abs_le.mpr ⟨(neg_le.mp l).trans ht.2.1,ht.2.2.trans u⟩,
    fun r hr => (hk r hr).trans k⟩

lemma RefillScale.one (s : RefillScale a) (n : Numeric a) (i : ℕ) :
    1 ≤ (a.R i : ℝ) := (show 1 ≤ a.β by linarith [s.large]).trans (radius_ge n i)

lemma RefillScale.card (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    {X : Cloud} {z : Plane} (hs : separated none a.η X)
    (h : ∀ x ∈ X, ‖x.1-z‖ ≤ 6*K₀ a*a.R j) : X.card ≤ (a.R j)^3 := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,pow_succ']
  exact (local_count v.2.2.1 (K_large a) (s.one n j) hs h).trans
    (mul_le_mul_of_nonneg_right (s.count.trans (radius_ge n j)) (sq_nonneg _))

lemma RefillScale.plane (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hi : (run a U).Input j) (X : Cloud) (hs : separated none a.η X)
    (hc : X.card ≤ (a.R j)^3) :
    |planeH a ((run a U).U j) X| ≤ 2*(a.R j:ℝ)^8 := by
  have sm := hi.1 j le_rfl
  have hβ : 0 ≤ a.β := by linarith [s.large]
  have hr := s.one n j
  have cnt : (X.card:ℝ) ≤ (a.R j:ℝ)^3 := by exact_mod_cast hc
  have hb := budget_le (a := a) v.2.2.2.2.2.2.2.2.2.2.1 j
  have u : |(run a U).U j none X| ≤ (a.R j:ℝ)^8 := by
    refine (plane_bound sm hs).trans ?_
    change (X.card:ℝ)*|a.budget j| ≤ _
    rw [abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_right (by positivity) (hb.2.trans n.reserve)).trans
      (cnt.trans (pow_le_pow_right₀ hr (by decide)))
  have pair : |∑ x ∈ X, ∑ y ∈ X.erase x, Gen.V a.w.m a.w.n ‖x.1-y.1‖| ≤
      (a.R j:ℝ)^3*((a.R j:ℝ)^3*a.R j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => (a.R j:ℝ)^3*a.R j) fun x hx => ?_).trans ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ => (a.R j:ℝ)) fun y hy => (s.pair _
          (hs _ hx _ (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm).le).trans
            (radius_ge n j)).trans ?_)
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_erase_le ..)).trans cnt)
        (by positivity)
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cnt (by positivity)
  unfold planeH
  refine (abs_add_le _ _).trans ((add_le_add ?_ u).trans_eq (by rw [two_mul]))
  rw [abs_mul]
  refine (mul_le_mul (show |-a.β/2| ≤ a.R j by
    rw [neg_div,abs_neg,abs_of_nonneg (by positivity)]; linarith [radius_ge n j])
      pair (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem local_polynomial (s : RefillScale a) (n : Numeric a) (v : a.Valid)
    (hi : (run a U).Input j) {A : Cloud} (hs : separated p a.η (ν.2.1 ∪ A))
    (near : ∀ x ∈ A, ‖liftAt p ν.1 x.1-ν.1‖ ≤ 2*K₀ a*a.R j) :
    |(run a U).localH j p ν A| ≤ 4*(a.R j:ℝ)^8 := by
  have hR := zero_lt_one.trans_le (s.one n j)
  have hK := K_large a
  have hk := zero_lt_one.trans_le hK
  have h := up_sep hs ν.1
  rw [Finset.image_union] at h
  change |localH a (run a U).U j p ν A| ≤ _
  rw [localH,← abs_neg,← zero_sub]
  refine average_error (fun _ => step_range _) (by positivity) ?_
  intro B sub pos
  obtain ⟨_,_,_,inc,_⟩ := retention hK hR sub pos
  have sep : separated none a.η (B ∪ up p ν.1 A) := by
    have le := Finset.union_subset_union sub (Finset.Subset.refl (up p ν.1 A))
    exact fun x hx y hy => h _ (le hx) _ (le hy)
  have cnt : (B ∪ up p ν.1 A).card ≤ (a.R j)^3 := by
    refine s.card n v (z := ν.1) sep ?_
    intro x hx
    rcases Finset.mem_union.mp hx with g|g
    · exact inc _ g
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp g
    exact (near _ hy).trans (by gcongr; norm_num)
  rw [zero_sub,abs_neg]
  exact (convolve_bound (Nat.cast_pos.mp hR) v.2.2.1 (by positivity)
    (s.plane n v hi) ν.1 sep cnt).trans_eq (by ring)

end Orient.Swap
