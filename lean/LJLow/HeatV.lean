import LJLow.Strain

/-!
# The variance bound for a system

The assumptions of the variance bound are verified for the set `Rset` of the good particles which are not in one
of the windows.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LJ.Local LowStatement

namespace Sys

/-- What is used about a system: `U` is the energy up to a constant, `c` is the reference energy, and the excess
`U - c` controls the pair terms and the number of points which are not hexagonal. -/
structure Hyp {m n ℓ : ℝ} {N : ℕ} (A : Sys N) (S : SPair m n ℓ) (c₀ c : ℝ) (Λ : Set Plane) (U : (Fin N → Plane) → ℝ) : Prop where
  ens : Ens Λ U c
  bd : Bornology.IsBounded Λ
  en : ∃ e₀, ∀ x, U x = A.en m n x + e₀
  sm : ∀ x z, Summable fun j => dcy n (z - A.pt x j)
  sepF : ∀ p p', p ≠ p' → ℓ ≤ ‖A.f p - A.f p'‖
  triv : ∀ (_ : A.F) (k : A.K), k = 0
  out : ∀ x ∈ confs Λ N, ∀ j, A.pt x j ∈ Λ → ∃ i, j = Sum.inl (i, 0)
  inj : ∀ᵐ x : Fin N → Plane, x ∈ confs Λ N → A.Inj x
  k0 : ∀ x ∈ confs Λ N, A.Inj x → 0 ≤ U x - c
  k1 : ∀ x ∈ confs Λ N, A.Inj x → ∀ T : Finset (Fin N × Fin N), (∀ q ∈ T, q.1 ≠ q.2) →
    ∑ q ∈ T, S.w (x q.1 - x q.2) ≤ 2 * (U x - c)
  k2 : ∀ x ∈ confs Λ N, A.Inj x → ∀ T : Finset (Fin N), (∀ i ∈ T, ¬ HexS ℓ (1 / 50) (range (A.pt x)) (x i)) →
    c₀ * T.card ≤ U x - c

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)
include hn hm

/-- The energy varies by a bounded amount in a cell. -/
lemma en_bdd {ℓ K₁ : ℝ} (hℓ : 0 < ℓ) (hK : 0 ≤ K₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (A : Sys N) {ρ : ℝ} (R : Finset (Fin N))
    (P : R → Fin 2 → ℤ) (y : {i // i ∉ R} → Plane), A.Rl n ℓ ρ K₁ R P y →
    (∀ x z, Summable fun j => dcy n (z - A.pt x j)) → ∀ u c, (∀ k, |cc ρ P u k| ≤ 1) → (∀ k, |cc ρ P c k| ≤ 1) →
      |A.en m n (glue R u y) - A.en m n (glue R c y)| ≤ C * N := by
  classical
  obtain ⟨D, hD, hV⟩ := SPair.abs_V_le hn hm (show 0 < ℓ / 2 by positivity)
  refine ⟨D * (4 * K₁), by positivity, fun {N} A {ρ} R P y H hs u c hu hc => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → ℝ, h = fun i => if i ∈ R then 1 else 0 := ⟨_, rfl⟩
  have h0 : ∀ i, 0 ≤ h i := fun i => by rw [hh]; simp only; split_ifs <;> norm_num
  have hR : ∀ i ∉ R, h i = 0 := fun i hi => by rw [hh]; exact ite_eq_right hi
  have hR1 : ∀ i ∈ R, h i = 1 := fun i hi => by rw [hh]; exact ite_eq_left hi
  have ex0 : ∀ j, 0 ≤ A.ex h j := fun j => by rcases j with ⟨i, k⟩ | p <;> simp [h0]
  have hsum : ∑ i, h i ≤ N := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (le_of_eq (by simp))
    rw [hh]; simp only; split_ifs <;> norm_num
  have pu := H.pairs hK hu h0 hR (hs _)
  have pc := H.pairs hK hc h0 hR (hs _)
  obtain ⟨X, hX⟩ : ∃ X, X = glue R u y := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = glue R c y := ⟨_, rfl⟩
  -- a pair with a moving particle is separated
  have far : ∀ v : R → Plane, (∀ k, |cc ρ P v k| ≤ 1) → ∀ i j, h i + A.ex h j ≠ 0 → j ≠ Sum.inl (i, 0) →
      ℓ / 2 ≤ ‖glue R v y i - A.pt (glue R v y) j‖ := fun v hv i j hij hj => by
    by_cases hi : i ∈ R
    · have h1 := H.sep v hv ⟨i, hi⟩ j hj
      have e := glue_mem v y ⟨i, hi⟩
      simp only at e
      rw [e]; exact h1
    · rw [hR i hi, zero_add] at hij
      rcases j with ⟨i', k⟩ | p
      · rw [ex_inl] at hij
        have hi' : i' ∈ R := by by_contra hc; exact hij (hR i' hc)
        have hne : (Sum.inl (i, -k) : A.J) ≠ Sum.inl (i', 0) := fun h => hi (by
          have := congrArg Prod.fst (Sum.inl.inj h); simp only at this; rw [this]; exact hi')
        have h1 := H.sep v hv ⟨i', hi'⟩ _ hne
        have e := glue_mem v y ⟨i', hi'⟩
        simp only at e
        rw [← e, pt_inl, map_neg] at h1
        rw [pt_inl, norm_sub_rev]
        refine h1.trans (le_of_eq (congrArg _ ?_)); abel
      · exact absurd rfl hij
  have fu := far u hu
  have fc := far c hc
  rw [← hX] at pu fu ⊢
  rw [← hY] at pc fc ⊢
  have XY : ∀ i ∉ R, X i = Y i := fun i hi => by
    rw [hX, hY, show glue R u y i = y ⟨i, hi⟩ from glue_not u y ⟨i, hi⟩, show glue R c y i = y ⟨i, hi⟩ from glue_not c y ⟨i, hi⟩]
  have term : ∀ i j, |A.wt j * Gen.V m n ‖X i - A.pt X j‖ - A.wt j * Gen.V m n ‖Y i - A.pt Y j‖| ≤
      D * (dcy n (X i - A.pt X j) * (h i + A.ex h j) + dcy n (Y i - A.pt Y j) * (h i + A.ex h j)) := fun i j => by
    have dX := (dcy_pos n (X i - A.pt X j)).le
    have dY := (dcy_pos n (Y i - A.pt Y j)).le
    have h3 : 0 ≤ h i + A.ex h j := add_nonneg (h0 i) (ex0 j)
    have triv : X i - A.pt X j = Y i - A.pt Y j → |A.wt j * Gen.V m n ‖X i - A.pt X j‖ - A.wt j * Gen.V m n ‖Y i - A.pt Y j‖| ≤
        D * (dcy n (X i - A.pt X j) * (h i + A.ex h j) + dcy n (Y i - A.pt Y j) * (h i + A.ex h j)) := fun e => by
      rw [e, sub_self, abs_zero]
      positivity
    by_cases hj : j = Sum.inl (i, 0)
    · refine triv ?_
      rw [hj, pt_inl, pt_inl, map_zero, add_zero, add_zero, sub_self, sub_self]
    by_cases hij : h i + A.ex h j = 0
    · refine triv ?_
      have h1 : h i = 0 := le_antisymm (by linarith [ex0 j]) (h0 i)
      have h2 : A.ex h j = 0 := le_antisymm (by linarith [h0 i]) (ex0 j)
      have hi : i ∉ R := fun hi => by rw [hR1 i hi] at h1; exact one_ne_zero h1
      rcases j with ⟨i', k⟩ | p
      · rw [ex_inl] at h2
        have hi' : i' ∉ R := fun hi => by rw [hR1 i' hi] at h2; exact one_ne_zero h2
        rw [pt_inl, pt_inl, XY i hi, XY i' hi']
      · rw [pt_inr, pt_inr, XY i hi]
    have h1 := hV _ (fu i j hij hj)
    have h2 := hV _ (fc i j hij hj)
    have h4 : 1 ≤ h i + A.ex h j := by
      by_cases hi : i ∈ R
      · rw [hR1 i hi]; linarith [ex0 j]
      · rcases j with ⟨i', k⟩ | p
        · rw [ex_inl, hR i hi, zero_add] at hij ⊢
          have hi' : i' ∈ R := by by_contra hc; exact hij (hR i' hc)
          rw [hR1 i' hi']
        · rw [ex_inr, hR i hi, add_zero] at hij; exact absurd rfl hij
    rw [← mul_sub, abs_mul, abs_of_nonneg (A.wt_nonneg j)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (A.wt_le j)).trans ((abs_sub _ _).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left h4 dX
    have h6 := mul_le_mul_of_nonneg_left h4 dY
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) hD
    linarith
  have sV : ∀ Z : Fin N → Plane, ∀ i, Summable fun j => A.wt j * Gen.V m n ‖Z i - A.pt Z j‖ := fun Z i => by
    have h2 := summable_V_of_dcy hn hm (hs Z (Z i))
    refine Summable.of_norm_bounded h2.norm fun j => ?_
    rw [norm_mul, Real.norm_of_nonneg (A.wt_nonneg j)]
    exact mul_le_of_le_one_left (norm_nonneg _) (A.wt_le j)
  have sR : ∀ i, Summable fun j => D * (dcy n (X i - A.pt X j) * (h i + A.ex h j) + dcy n (Y i - A.pt Y j) * (h i + A.ex h j)) :=
    fun i => ((pu.1 i).add (pc.1 i)).mul_left D
  unfold en
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑' j, A.wt j * Gen.V m n ‖X i - A.pt X j‖ - ∑' j, A.wt j * Gen.V m n ‖Y i - A.pt Y j‖|
      ≤ ∑ i, ∑' j, D * (dcy n (X i - A.pt X j) * (h i + A.ex h j) + dcy n (Y i - A.pt Y j) * (h i + A.ex h j)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← (sV X i).tsum_sub (sV Y i), ← Real.norm_eq_abs]
        exact tsum_of_norm_bounded (sR i).hasSum fun j => by rw [Real.norm_eq_abs]; exact term i j
    _ = D * (∑ i, ∑' j, dcy n (X i - A.pt X j) * (h i + A.ex h j) + ∑ i, ∑' j, dcy n (Y i - A.pt Y j) * (h i + A.ex h j)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_mul_left, (pu.1 i).tsum_add (pc.1 i)]
    _ ≤ D * (2 * K₁ * N + 2 * K₁ * N) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (pu.2.trans ?_) (pc.2.trans ?_)) hD
        · exact mul_le_mul_of_nonneg_left hsum (by positivity)
        · exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

omit hn hm

/-- The injectivity of the configuration depends only on the particles which are not separated. -/
lemma inj_of_sep {N : ℕ} {A : Sys N} (htriv : ∀ (_ : A.F) (k : A.K), k = 0) {R : Finset (Fin N)} {u u₀ : R → Plane} {y : {i // i ∉ R} → Plane}
    (h : ∀ (i : R) (j : A.J), j ≠ Sum.inl (i.1, 0) → u i ≠ A.pt (glue R u y) j) (h₀ : A.Inj (glue R u₀ y)) : A.Inj (glue R u y) := by
  obtain ⟨X, hX⟩ : ∃ X, X = glue R u y := ⟨_, rfl⟩
  rw [← hX] at h ⊢
  -- a coincidence with a point of a separated particle is impossible
  have key : ∀ (i : Fin N) (k : A.K) (j : A.J), i ∈ R → A.pt X (Sum.inl (i, k)) = A.pt X j → Sum.inl (i, k) = j := fun i k j hi hj => by
    by_contra hne
    have e : u ⟨i, hi⟩ = X i := by rw [hX]; exact (glue_mem u y ⟨i, hi⟩).symm
    rcases j with ⟨i', k'⟩ | p
    · refine h ⟨i, hi⟩ (Sum.inl (i', k' - k)) (fun h1 => hne ?_) ?_
      · have h2 := Sum.inl.inj h1
        have h3 := congrArg Prod.fst h2
        have h4 := congrArg Prod.snd h2
        simp only at h3 h4
        rw [h3, sub_eq_zero.mp h4]
      · rw [e, pt_inl, map_sub]
        rw [pt_inl, pt_inl] at hj
        rw [← add_sub_assoc, ← hj, add_sub_cancel_right]
    · refine h ⟨i, hi⟩ (Sum.inr p) (fun h1 => by cases h1) ?_
      rw [e, ← hj, pt_inl, htriv p k, map_zero, add_zero]
  have XY : ∀ j : A.J, (∀ i k, j = Sum.inl (i, k) → i ∉ R) → A.pt X j = A.pt (glue R u₀ y) j := fun j hj => by
    rcases j with ⟨i, k⟩ | p
    · have hi := hj i k rfl
      rw [pt_inl, pt_inl, hX, show glue R u y i = y ⟨i, hi⟩ from glue_not u y ⟨i, hi⟩,
        show glue R u₀ y i = y ⟨i, hi⟩ from glue_not u₀ y ⟨i, hi⟩]
    · rfl
  intro j j' hjj
  by_cases h1 : ∀ i k, j = Sum.inl (i, k) → i ∉ R
  · by_cases h2 : ∀ i k, j' = Sum.inl (i, k) → i ∉ R
    · rw [XY j h1, XY j' h2] at hjj; exact h₀ hjj
    · push Not at h2
      obtain ⟨i, k, rfl, hi⟩ := h2
      exact (key i k j hi hjj.symm).symm
  · push Not at h1
    obtain ⟨i, k, rfl, hi⟩ := h1
    exact key i k j' hi hjj

/-- Fubini for null sets. -/
lemma ae_glue {N : ℕ} (s : Finset (Fin N)) {p : (Fin N → Plane) → Prop} (hp : ∀ᵐ x, p x) :
    ∀ᵐ y : {i // i ∉ s} → Plane, ∀ᵐ u : s → Plane, p (glue s u y) := by
  have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => Plane) (· ∈ s)).symm
  have h1 := h.quasiMeasurePreserving.ae hp
  rw [Measure.volume_eq_prod] at h1
  have h2 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
  unfold glue
  convert h2 <;> rfl

open Classical in
/-- The good particles which are not in a window. -/
noncomputable def Rset {N : ℕ} (A : Sys N) (n ℓ r₀ K₀ ρ : ℝ) (K : ℕ) (τ : Fin 2 → ℤ) (Λ : Set Plane) (Q : Fin N × Fin 2 → ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i => ¬ Anc ℓ K τ (3 * ℓ) (fun a => ρ * Q (i, a)) ∧
    ∃ x, KU ρ (unc Q) x ∧ A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i

lemma mem_Rset {N : ℕ} {A : Sys N} {n ℓ r₀ K₀ ρ : ℝ} {K : ℕ} {τ : Fin 2 → ℤ} {Λ : Set Plane} {Q : Fin N × Fin 2 → ℤ} {i : Fin N} :
    i ∈ A.Rset n ℓ r₀ K₀ ρ K τ Λ Q ↔ ¬ Anc ℓ K τ (3 * ℓ) (fun a => ρ * Q (i, a)) ∧
      ∃ x, KU ρ (unc Q) x ∧ A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i := by
  classical
  unfold Rset; simp

include hn hm

/-- **The assumptions of the variance bound hold.** -/
theorem varHyp {ℓ : ℝ} (hℓ : 0 < ℓ) (S : SPair m n ℓ) {K : ℕ} (hK : 1 ≤ K) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ C CS : ℝ, 0 ≤ C ∧ 0 ≤ CS ∧ ∀ {N : ℕ} {A : Sys N} {c₀ c : ℝ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ}, A.Hyp S c₀ c Λ U →
      ∀ {ρ r₀ : ℝ}, 0 < ρ → ρ ≤ ℓ / 2000 → ℓ ≤ r₀ → ∀ τ, ∃ F : Finset ℤ,
        VarHyp Λ U c ρ (C * ρ) CS (C * N * ρ) F (A.Rset n ℓ r₀ K₀ ρ K τ Λ) := by
  have hK₁ : 0 ≤ (1 + ℓ) ^ n * K₀ := by positivity
  obtain ⟨C₁, hC₁, h1⟩ := second_diff hn hm hℓ hK₁
  obtain ⟨C₂, hC₂, h2⟩ := en_bdd hn hm hℓ hK₁
  obtain ⟨CS, hCS, h3⟩ := strain S hn hℓ hK
  refine ⟨C₁, CS, hC₁, hCS, fun {N A c₀ c Λ U} H {ρ r₀} hρ hρℓ hr₀ τ => ?_⟩
  obtain ⟨B, hB⟩ := H.bd.exists_norm_le
  obtain ⟨M, hM⟩ := exists_nat_ge (B / ρ + 1)
  have hcell : ∀ Q, ∀ i ∈ A.Rset n ℓ r₀ K₀ ρ K τ Λ Q, ∀ z : Plane, (∀ a, |z a / ρ - Q (i, a)| < 1) → z ∈ Λ := fun Q i hi z hz => by
    obtain ⟨-, x, hx, hg⟩ := mem_Rset.mp hi
    refine hg.2.2.1 ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (norm_le_of_coord hρ.le fun a => ?_).trans (show 3 * ρ ≤ r₀ by linarith)
    have h4 := (hx (i, a))
    rw [cc_unc] at h4
    rw [PiLp.sub_apply]
    have e : z a - x i a = ρ * ((z a / ρ - Q (i, a)) - (x i a / ρ - Q (i, a))) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hρ]
    have h5 : |(z a / ρ - Q (i, a)) - (x i a / ρ - Q (i, a))| ≤ 2 := (abs_sub _ _).trans (by linarith [hz a, h4.le])
    nlinarith
  refine ⟨Finset.Icc (-(M : ℤ)) M, ?_, hcell, fun Q => ?_⟩
  · intro z hz a k hk
    have h4 := (abs_apply_le z a).trans (hB z hz)
    have h5 : |z a / ρ| ≤ B / ρ := by rw [abs_div, abs_of_pos hρ]; exact div_le_div_of_nonneg_right h4 hρ.le
    have h6 : |(k : ℝ)| ≤ M := by
      have e : (k : ℝ) = z a / ρ - (z a / ρ - k) := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    rw [Finset.mem_Icc, ← abs_le]
    exact_mod_cast h6
  · obtain ⟨R, hRd⟩ : ∃ R, R = A.Rset n ℓ r₀ K₀ ρ K τ Λ Q := ⟨_, rfl⟩
    have hR1 : ∀ i, Anc ℓ K τ (3 * ℓ) (fun a => ρ * Q (i, a)) → i ∉ R := fun i hi hR => by
      rw [hRd] at hR; exact (mem_Rset.mp hR).1 hi
    have hR2 : ∀ i ∈ R, ∃ x, KU ρ (unc Q) x ∧ A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i := fun i hi => by
      rw [hRd] at hi; exact (mem_Rset.mp hi).2
    have hcell' : ∀ i ∈ R, ∀ z : Plane, (∀ a, |z a / ρ - Q (i, a)| < 1) → z ∈ Λ := fun i hi => by
      rw [hRd] at hi; exact hcell Q i hi
    rw [← hRd]
    filter_upwards [ae_glue R H.inj] with y hy hyΛ hyK
    have hRl := rl_of_good (by linarith) hℓ hρ hρℓ hR2 (fun k => (hyK k).le)
    -- the configurations are injective
    have mem : ∀ u : R → Plane, (∀ i, u i ∈ Λ) → glue R u y ∈ confs Λ N := fun u hu i => by
      by_cases hi : i ∈ R
      · rw [show glue R u y i = u ⟨i, hi⟩ from glue_mem u y ⟨i, hi⟩]; exact hu _
      · rw [show glue R u y i = y ⟨i, hi⟩ from glue_not u y ⟨i, hi⟩]; exact hyΛ _
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : R → Plane, A.Inj (glue R u₀ y) := by
      by_contra hc
      push Not at hc
      have h4 : ∀ᵐ u : R → Plane, u ∉ (univ.pi fun _ => Λ) := by
        filter_upwards [hy] with u hu hmem
        exact hc u (hu (mem u fun i => hmem i (mem_univ i)))
      have h5 : volume (univ.pi fun _ : R => Λ) = 0 := by
        have := ae_iff.mp h4
        simp only [not_not] at this
        exact this
      rw [volume_pi_pi, Finset.prod_eq_zero_iff] at h5
      obtain ⟨i, -, hi⟩ := h5
      exact H.ens.pos hi
    have cellΛ : ∀ u : R → Plane, KU ρ (labs R Q) u → glue R u y ∈ confs Λ N := fun u hu =>
      mem u fun i => hcell' i i.2 _ fun a => hu (i, a)
    have cinj : ∀ u : R → Plane, KU ρ (labs R Q) u → A.Inj (glue R u y) := fun u hu =>
      inj_of_sep H.triv (fun i j hj h0 => by
        have h4 := hRl.sep u (fun k => (hu k).le) i j hj
        rw [h0, sub_self, norm_zero] at h4; linarith) hu₀
    obtain ⟨e₀, he₀⟩ := H.en
    have bdd : ∀ u, KU ρ (labs R Q) u → |U (glue R u y) - U (glue R (ctr ρ (labs R Q)) y)| ≤ C₂ * N := fun u hu => by
      have h4 := h2 A R (labs R Q) y hRl H.sm u (ctr ρ (labs R Q)) (fun k => (hu k).le) (fun k => by rw [cc_ctr hρ]; simp)
      rw [he₀, he₀, add_sub_add_right_eq_sub]; exact h4
    refine ⟨H.ens.mU.comp (measurable_glue R y), (H.ens.mU.comp (measurable_glue R y)).sub_const c,
      fun u hu => H.k0 _ (cellΛ u hu) (cinj u hu), ⟨U (glue R (ctr ρ (labs R Q)) y) + C₂ * N - c, fun u hu => ?_⟩,
      ⟨|U (glue R (ctr ρ (labs R Q)) y)| + C₂ * N, fun u hu => ?_⟩, fun c' hc' => ?_, fun u u' hu hu' => ?_⟩
    · have := (abs_le.mp (bdd u hu)).2; linarith
    · have h4 := bdd u hu
      have h5 := abs_sub_abs_le_abs_sub (U (glue R u y)) (U (glue R (ctr ρ (labs R Q)) y))
      linarith
    · obtain ⟨L, hL1, hL2⟩ := h1 A hρ (by linarith) R (labs R Q) y hRl H.sm c' hc'
      refine ⟨L, hL1, fun w ε p q h hw _ _ => ?_⟩
      have hw' : ∀ k : R × Fin 2, |w k.1 k.2| ≤ 2 * ρ := fun k => by
        have := cell_dist hρ (fun k => (hw k).le) hc' k
        rwa [Pi.add_apply, PiLp.add_apply, add_sub_cancel_left] at this
      have h4 := hL2 w ε p q h hw'
      rw [he₀, he₀, he₀]
      refine le_trans (le_of_eq ?_) h4
      have h5 := h.hp
      have h6 := h.hq
      linear_combination e₀ / 2 * h5 + e₀ / 2 * h6
    · exact h3 hρ hρℓ hR1 hR2 hyK hu hu' (H.k1 _ (cellΛ u hu) (cinj u hu)) (H.k1 _ (cellΛ u' hu') (cinj u' hu'))

end Sys

end LJ.Low