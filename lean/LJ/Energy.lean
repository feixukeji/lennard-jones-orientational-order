import LJ.AuxData

/-!
# The energy bound for finitely many particles

Lower bound from positive definiteness, upper bound from finite blocks of the optimal
triangular lattice.
-/

open Filter Topology
open scoped BigOperators

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat Node)

/-- The normalisation length `λ = a √b`: physical coordinates are `λ` times normalised ones. -/
noncomputable def lam : ℝ := aLJ * Real.sqrt b

lemma lam_pos : 0 < lam := mul_pos aLJ_pos (Real.sqrt_pos.mpr b_pos)

lemma lam_sq : lam ^ 2 = aLJ ^ 2 * b := by
  unfold lam
  rw [mul_pow, Real.sq_sqrt b_pos.le]

lemma V_dist_eq (x y : Plane) : V (dist x y) = W (b * ‖lam⁻¹ • y - lam⁻¹ • x‖ ^ 2) := by
  refine V_eq_W ?_
  have hb := b_pos.ne'
  have ha := aLJ_pos.ne'
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, dist_comm, dist_eq_norm,
    inv_pow, lam_sq]
  field_simp

/-! ### Lower bound -/

lemma sum_offdiag_eq_two_energy {N : ℕ} (x : Fin N → Plane) :
    ∑ i, ∑ j, (if i = j then (0 : ℝ) else V (dist (x i) (x j))) = 2 * energy x := by
  set F : Fin N → Fin N → ℝ := fun i j => V (dist (x i) (x j)) with hF
  have h1 : ∀ i, ∑ j, (if i = j then (0 : ℝ) else F i j) =
      ∑ j ∈ Finset.Ioi i, F i j + ∑ j ∈ Finset.Iio i, F i j := by
    intro i
    rw [← Finset.sum_union]
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      constructor
      · intro h
        exact (lt_or_gt_of_ne h)
      · rintro (h | h)
        · exact h.ne
        · exact h.ne'
    · rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_Ioi] at hj
      rw [Finset.mem_Iio] at hj'
      exact lt_irrefl _ (hj.trans hj')
  have h2 : ∑ i, ∑ j ∈ Finset.Iio i, F i j = ∑ j, ∑ i ∈ Finset.Ioi j, F i j := by
    exact Finset.sum_comm' (fun i j => by simp)
  have h3 : ∑ j, ∑ i ∈ Finset.Ioi j, F i j = ∑ j, ∑ i ∈ Finset.Ioi j, F j i := by
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    simp only [hF, dist_comm]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, h2, h3]
  unfold energy
  simp only [hF]
  ring

theorem energy_lower (D : AuxData) {N : ℕ} (hN : 0 < N) (x : Fin N → Plane)
    (hx : Function.Injective x) : (N : ℝ) * eTri < energy x := by
  set u : Fin N → Plane := fun i => lam⁻¹ • x i with hu
  have hpos := D.main.sum_pairs_pos D.g_nonneg D.g_pos_small hN u
  have hterm : ∀ i j, D.main.f (b * ‖u j - u i‖ ^ 2) ≤
      (if i = j then (0 : ℝ) else V (dist (x i) (x j))) +
        (if i = j then -2 * eTri else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [D.f_zero]
    · rw [if_neg h, if_neg h, add_zero, V_dist_eq (x i) (x j)]
      refine D.le_W _ (mul_pos b_pos (pow_pos (norm_pos_iff.mpr ?_) 2))
      rw [sub_ne_zero]
      intro he
      exact h (hx ((smul_right_injective Plane (inv_ne_zero lam_pos.ne') he).symm))
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm i j))
  simp only [Finset.sum_add_distrib] at hle
  have hdiag : ∑ i : Fin N, ∑ j : Fin N, (if i = j then -2 * eTri else 0) = N * (-2 * eTri) := by
    simp [Finset.sum_ite_eq]
  rw [hdiag, sum_offdiag_eq_two_energy] at hle
  nlinarith

/-! ### Upper bound -/

lemma triPoint_sub (a : ℝ) (p q : ℤ × ℤ) : triPoint a p - triPoint a q = triPoint a (p - q) := by
  ext i
  fin_cases i <;> simp [triPoint] <;> ring

lemma hexNat_zero' : hexNat (0 : ℤ × ℤ) = 0 := by decide

lemma W_zero : W 0 = 0 := by simp [W]

lemma W_hex_nonpos (p : ℤ × ℤ) : W (hexNat p) ≤ 0 := by
  rcases Nat.eq_zero_or_pos (hexNat p) with h | h
  · rw [h]; simp [W_zero]
  · exact (W_nat_neg h).le

lemma V_dist_triPoint (p q : ℤ × ℤ) :
    V (dist (triPoint aLJ p) (triPoint aLJ q)) = W (hexNat (p - q)) := by
  rw [dist_eq_norm, triPoint_sub, V_norm_triPoint]

/-- `∑_{p, q ∈ S} W`. -/
noncomputable def Esum (S : Finset (ℤ × ℤ)) : ℝ := ∑ p ∈ S, ∑ q ∈ S, W (hexNat (p - q))

lemma Esum_nonpos (S : Finset (ℤ × ℤ)) : Esum S ≤ 0 :=
  Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => W_hex_nonpos _

lemma Esum_anti {S T : Finset (ℤ × ℤ)} (h : T ⊆ S) : Esum S ≤ Esum T := by
  have neg_mono : ∀ (f : ℤ × ℤ → ℝ), (∀ x, f x ≤ 0) → ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x := by
    intro f hf
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => -f x) h
      (fun x _ _ => neg_nonneg.mpr (hf x))
    simp only [Finset.sum_neg_distrib] at this
    linarith
  refine (neg_mono _ (fun p => Finset.sum_nonpos fun _ _ => W_hex_nonpos _)).trans ?_
  exact Finset.sum_le_sum fun p _ => neg_mono _ (fun q => W_hex_nonpos _)

lemma triPoint_injective {a : ℝ} (ha : a ≠ 0) : Function.Injective (triPoint a) := by
  intro p q h
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [triPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have e2 : (p.2 : ℝ) = q.2 := mul_left_cancel₀ h3 (mul_left_cancel₀ ha h1)
  have e1 := mul_left_cancel₀ ha h0
  rw [e2] at e1
  have e1' : (p.1 : ℝ) = q.1 := by linarith
  exact Prod.ext (by exact_mod_cast e1') (by exact_mod_cast e2)

/-- A configuration on the lattice points of `S`. -/
lemma exists_config (S : Finset (ℤ × ℤ)) :
    ∃ x : Fin S.card → Plane, Function.Injective x ∧ energy x = Esum S / 2 := by
  set e : Fin S.card ≃ S := S.equivFin.symm with he
  refine ⟨fun i => triPoint aLJ (e i).1, ?_, ?_⟩
  · intro i j h
    exact e.injective (Subtype.ext (triPoint_injective aLJ_pos.ne' h))
  · have h := sum_offdiag_eq_two_energy (fun i => triPoint aLJ (e i).1)
    have h1 : ∀ i j, (if i = j then (0 : ℝ) else V (dist (triPoint aLJ (e i).1)
        (triPoint aLJ (e j).1))) = W (hexNat ((e i).1 - (e j).1)) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, sub_self, hexNat_zero', Nat.cast_zero, W_zero]
      · rw [if_neg hij, V_dist_triPoint]
    simp only [h1] at h
    have h2 : ∑ i, ∑ j, W (hexNat ((e i).1 - (e j).1)) = Esum S := by
      unfold Esum
      rw [← Finset.sum_coe_sort S (fun p => ∑ q ∈ S, W (hexNat (p - q))),
        ← e.sum_comp (fun p : S => ∑ q ∈ S, W (hexNat (p.1 - q)))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_coe_sort S (fun q => W (hexNat ((e i).1 - q))),
        ← e.sum_comp (fun q : S => W (hexNat ((e i).1 - q.1)))]
    rw [h2] at h
    linarith

lemma nonempty_config (N : ℕ) :
    ((fun x : Fin N → Plane => energy x) '' {x | Function.Injective x}).Nonempty := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (ℤ × ℤ) N
  obtain ⟨x, hx, _⟩ := exists_config S
  subst hS
  exact ⟨_, x, hx, rfl⟩

lemma minEnergy_le (D : AuxData) {N : ℕ} (hN : 0 < N) (T : Finset (ℤ × ℤ)) (hT : T.card ≤ N) :
    minEnergy N ≤ Esum T / 2 := by
  obtain ⟨S, hTS, hS⟩ := Infinite.exists_superset_card_eq T N hT
  obtain ⟨x, hx, hE⟩ := exists_config S
  subst hS
  have hbdd : BddBelow ((fun x : Fin S.card → Plane => energy x) '' {x | Function.Injective x}) := by
    refine ⟨S.card * eTri, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (energy_lower D hN y hy).le
  refine (csInf_le hbdd ⟨x, hx, rfl⟩).trans ?_
  change energy x ≤ Esum T / 2
  rw [hE]
  linarith [Esum_anti hTS]

/-- The `L × L` block. -/
def block (L : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) L ×ˢ Finset.Ico (0 : ℤ) L

lemma card_block (L : ℕ) : (block L).card = L ^ 2 := by
  simp [block, sq]

/-- The square `[-R, R]²`. -/
def square (R : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

lemma Esum_block_le {L R : ℕ} (h : 2 * R ≤ L) :
    Esum (block L) ≤ ((L - 2 * R : ℕ) : ℝ) ^ 2 * ∑ d ∈ square R, W (hexNat d) := by
  set I : Finset (ℤ × ℤ) := Finset.Ico (R : ℤ) (L - R) ×ˢ Finset.Ico (R : ℤ) (L - R) with hI
  have hsub : I ⊆ block L := by
    intro p hp
    simp only [hI, block, Finset.mem_product, Finset.mem_Ico] at hp ⊢
    omega
  have hcard : I.card = (L - 2 * R) ^ 2 := by
    have : ((L : ℤ) - R - R).toNat = L - 2 * R := by omega
    simp [hI, sq, this]
  have h1 : ∀ p ∈ I, ∑ q ∈ block L, W (hexNat (p - q)) ≤ ∑ d ∈ square R, W (hexNat d) := by
    intro p hp
    have hsq : (square R).image (fun d => p - d) ⊆ block L := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      simp only [hI, block, square, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc,
        Prod.fst_sub, Prod.snd_sub] at hp hd ⊢
      omega
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => -W (hexNat (p - q))) hsq
      (fun q _ _ => neg_nonneg.mpr (W_hex_nonpos _))
    rw [Finset.sum_image (fun d _ d' _ h => sub_right_injective h)] at this
    simp only [Finset.sum_neg_distrib, sub_sub_cancel] at this
    linarith
  have h2 : Esum (block L) ≤ ∑ p ∈ I, ∑ q ∈ block L, W (hexNat (p - q)) := by
    unfold Esum
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p => -∑ q ∈ block L, W (hexNat (p - q))) hsub
      (fun p _ _ => neg_nonneg.mpr (Finset.sum_nonpos fun _ _ => W_hex_nonpos _))
    simp only [Finset.sum_neg_distrib] at this ⊢
    linarith
  refine h2.trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  ring

lemma summable_W_all : Summable (fun d : ℤ × ℤ => W (hexNat d)) := by
  have h : Summable (fun p : NZ => W (hexNat p.1)) := summable_W
  have h2 : Summable ((fun d : ℤ × ℤ => W (hexNat d)) ∘
      ((↑) : (({(0 : ℤ × ℤ)} : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)) → ℤ × ℤ)) := by
    exact (Equiv.subtypeEquivRight (p := fun d => d ∈
      (({(0 : ℤ × ℤ)} : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ))) (q := fun d => d ≠ 0)
      (fun d => by simp)).summable_iff.mpr h
  exact (Finset.summable_compl_iff _).mp h2

lemma tsum_W_all : ∑' d : ℤ × ℤ, W (hexNat d) = 2 * eTri := by
  have := summable_W_all.sum_add_tsum_subtype_compl {(0 : ℤ × ℤ)}
  rw [Finset.sum_singleton, hexNat_zero', Nat.cast_zero, W_zero, zero_add] at this
  rw [← this, eTri_eq]
  have h : ∑' x : {x // x ∉ ({(0 : ℤ × ℤ)} : Finset (ℤ × ℤ))}, W (hexNat x.1) =
      ∑' p : NZ, W (hexNat p.1) :=
    (Equiv.subtypeEquivRight (fun p => by simp)).tsum_eq (fun p : NZ => W (hexNat p.1))
  rw [h]; ring

lemma tendsto_square : Tendsto square atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun R R' h => ?_) (fun d => ?_)
  · intro p hp
    simp only [square, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · refine ⟨d.1.natAbs + d.2.natAbs, ?_⟩
    simp only [square, Finset.mem_product, Finset.mem_Icc]
    omega

lemma tendsto_sum_square :
    Tendsto (fun R => ∑ d ∈ square R, W (hexNat d)) atTop (𝓝 (2 * eTri)) := by
  rw [← tsum_W_all]
  exact summable_W_all.hasSum.comp tendsto_square

lemma tendsto_natSqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun M => ⟨M * M, fun N hN => Nat.le_sqrt.mpr hN⟩

theorem energyBound_of_aux (D : AuxData) : EnergyBound := by
  refine ⟨fun N hN x hx => energy_lower D (by omega) x hx, ?_⟩
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine lt_of_lt_of_le hc ?_
    rw [le_div_iff₀ hN', mul_comm]
    refine le_csInf (nonempty_config N) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (energy_lower D hN y hy).le
  · -- choose a square
    have h1 : Tendsto (fun R => (∑ d ∈ square R, W (hexNat d)) / 2) atTop (𝓝 eTri) := by
      have := tendsto_sum_square.div_const 2
      simpa [mul_div_cancel_left₀] using this
    obtain ⟨R, hR⟩ := (h1.eventually (eventually_lt_nhds hc)).exists
    set σ := (∑ d ∈ square R, W (hexNat d)) / 2 with hσ
    have h2 : Tendsto (fun L : ℕ => σ * (((L : ℝ) - 2 * R) / ((L : ℝ) + 1)) ^ 2) atTop (𝓝 σ) := by
      have h3 : Tendsto (fun L : ℕ => (((L : ℝ) - 2 * R) / ((L : ℝ) + 1))) atTop (𝓝 1) := by
        have h4 : Tendsto (fun L : ℕ => 1 - (2 * R + 1) * (1 / ((L : ℝ) + 1))) atTop
            (𝓝 (1 - (2 * R + 1) * 0)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_sub 1
        rw [mul_zero, sub_zero] at h4
        refine h4.congr (fun L => ?_)
        have : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      have := (h3.pow 2).const_mul σ
      simpa using this
    have h5 : ∀ᶠ N : ℕ in atTop,
        σ * ((((Nat.sqrt N : ℕ) : ℝ) - 2 * R) / (((Nat.sqrt N : ℕ) : ℝ) + 1)) ^ 2 < c :=
      tendsto_natSqrt.eventually (h2.eventually (eventually_lt_nhds hR))
    filter_upwards [h5, eventually_gt_atTop 0,
      tendsto_natSqrt.eventually (eventually_ge_atTop (2 * R))] with N h6 hN hL
    set L := Nat.sqrt N with hLdef
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hLN : L ^ 2 ≤ N := Nat.sqrt_le' N
    have hNL : N ≤ (L + 1) ^ 2 := (Nat.lt_succ_sqrt' N).le
    refine lt_of_le_of_lt ?_ h6
    have h7 : minEnergy N ≤ Esum (block L) / 2 :=
      minEnergy_le D hN _ (by rw [card_block]; exact hLN)
    have h8 := Esum_block_le (L := L) (R := R) hL
    have h9 : minEnergy N ≤ σ * ((L : ℝ) - 2 * R) ^ 2 := by
      refine h7.trans ?_
      have hc' : ((L - 2 * R : ℕ) : ℝ) = (L : ℝ) - 2 * R := by
        rw [Nat.cast_sub hL]; push_cast; ring
      rw [hc'] at h8
      rw [hσ]; linarith
    have hσ0 : σ ≤ 0 := by
      have : ∑ d ∈ square R, W (hexNat d) ≤ 0 := Finset.sum_nonpos fun _ _ => W_hex_nonpos _
      rw [hσ]; linarith
    have hneg : σ * ((L : ℝ) - 2 * R) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hσ0 (sq_nonneg _)
    have hNL' : (N : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by exact_mod_cast hNL
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hN' (by positivity)]
    calc minEnergy N * ((L : ℝ) + 1) ^ 2 ≤ (σ * ((L : ℝ) - 2 * R) ^ 2) * ((L : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
      _ ≤ (σ * ((L : ℝ) - 2 * R) ^ 2) * N := mul_le_mul_of_nonpos_left hNL' hneg

end LJ
