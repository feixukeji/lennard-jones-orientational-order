import LJLow.SysB

/-!
# The strain bound

The displacement of the good particles between two configurations with the same labels is controlled by the
excess energies of the two configurations: near every good particle there are two adjacent particles which are
not moved, and the estimate is propagated from them by the rigidity of the patch.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LJ.Local LowStatement

/-- The windows of fixed particles. -/
def Anc (ℓ : ℝ) (K : ℕ) (τ : Fin 2 → ℤ) (h : ℝ) (z : Fin 2 → ℝ) : Prop :=
  ∃ e : Fin 2 → ℤ, ∀ a, |z a - 10 * ℓ * (K * e a + τ a)| ≤ h

lemma abs_apply_le (v : Plane) (a : Fin 2) : |v a| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [norm_two]
  fin_cases a
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (v 1)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg (v 0)]

namespace Sys

/-- The patch near a good particle, with two fixed particles. -/
lemma patch_of_good {ℓ : ℝ} (hℓ : 0 < ℓ) {K : ℕ} (hK : 1 ≤ K) {N : ℕ} {A : Sys N} {n r₀ K₀ ρ : ℝ} {Λ : Set Plane}
    (hρ : 0 < ρ) (hρℓ : ρ ≤ ℓ / 2000) {R : Finset (Fin N)} {Q : Fin N × Fin 2 → ℤ} {τ : Fin 2 → ℤ}
    (hA : ∀ i, Anc ℓ K τ (3 * ℓ) (fun a => ρ * Q (i, a)) → i ∉ R) {i : Fin N} {x : Fin N → Plane} (hx : KU ρ (unc Q) x)
    (hg : A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i) :
    ∃ (g p : Plane) (φ : ℤ × ℤ → Fin N) (v₀ : ℤ × ℤ), ‖g‖ = ℓ ∧ φ 0 = i ∧
      (∀ v, Bx (32 * K + 6) v → ∀ X : Fin N → Plane, (∀ k, |cc ρ (unc Q) X k| ≤ 1) → ‖X (φ v) - (p + lat g v)‖ ≤ ℓ / 400) ∧
      |v₀.1| + |v₀.2| ≤ (16 * K + 2 : ℕ) ∧ φ v₀ ∉ R ∧ φ (v₀ + (1, 0)) ∉ R := by
  obtain ⟨-, -, -, g, hgℓ, φ, hφ0, hφ⟩ := hg
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hper : 0 < 10 * ℓ * K := by positivity
  -- the nearest window
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → ℤ, ∀ a, |x i a - 10 * ℓ * (K * e a + τ a)| ≤ 5 * ℓ * K := by
    refine ⟨fun a => round ((x i a - 10 * ℓ * τ a) / (10 * ℓ * K)), fun a => ?_⟩
    have h1 := abs_sub_round ((x i a - 10 * ℓ * τ a) / (10 * ℓ * K))
    have e1 : x i a - 10 * ℓ * (K * (round ((x i a - 10 * ℓ * τ a) / (10 * ℓ * K)) : ℤ) + τ a) =
        10 * ℓ * K * ((x i a - 10 * ℓ * τ a) / (10 * ℓ * K) - (round ((x i a - 10 * ℓ * τ a) / (10 * ℓ * K)) : ℤ)) := by
      field_simp; ring
    rw [e1, abs_mul, abs_of_pos hper]
    calc _ ≤ 10 * ℓ * K * (1 / 2) := mul_le_mul_of_nonneg_left h1 hper.le
      _ = _ := by ring
  obtain ⟨w, hw⟩ : ∃ w : Plane, ∀ a, w a = 10 * ℓ * (K * e a + τ a) := ⟨WithLp.toLp 2 fun a => 10 * ℓ * (K * e a + τ a), fun a => rfl⟩
  have hxw : ‖w - x i‖ ≤ 8 * ℓ * K := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_two]; simp only [PiLp.sub_apply]
    have h0 := he 0
    have h1 := he 1
    rw [← hw, abs_sub_comm] at h0 h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2 h3
    nlinarith [sq_nonneg (ℓ * K)]
  obtain ⟨v₀, hv₀⟩ := exists_near_lat hℓ hgℓ (w - x i)
  have hv1 : (|(v₀.1 : ℝ)| + |(v₀.2 : ℝ)|) ≤ 16 * K + 2 := by
    have h1 := le_norm_lat g v₀
    rw [hgℓ] at h1
    have h2 : ‖lat g v₀‖ ≤ 8 * ℓ * K + 2 / 3 * ℓ := by
      calc ‖lat g v₀‖ = ‖(w - x i) - (w - x i - lat g v₀)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hxw hv₀)
    have h3 : (|(v₀.1 : ℝ)| + |(v₀.2 : ℝ)|) * ℓ ≤ (16 * K + 2) * ℓ := by linarith
    exact le_of_mul_le_mul_right h3 hℓ
  have hv2 : |v₀.1| + |v₀.2| ≤ (16 * K + 2 : ℕ) := by
    have : ((|v₀.1| + |v₀.2| : ℤ) : ℝ) ≤ ((16 * K + 2 : ℕ) : ℤ) := by push_cast; exact hv1
    exact_mod_cast this
  have near : ∀ v, Bx (32 * K + 6) v → ∀ X : Fin N → Plane, (∀ k, |cc ρ (unc Q) X k| ≤ 1) →
      ‖X (φ v) - (x i + lat g v)‖ ≤ ℓ / 400 := fun v hv X hX => by
    have h1 := cell_dist' hρ hX (fun k => (hx k).le) (φ v)
    have h2 := hφ v hv
    calc ‖X (φ v) - (x i + lat g v)‖ = ‖(X (φ v) - x (φ v)) + (x (φ v) - (x i + lat g v))‖ := by rw [sub_add_sub_cancel]
      _ ≤ 3 * ρ + ℓ / 1000 := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ ℓ / 400 := by linarith
  -- particles near the centre of the window are fixed
  have fix : ∀ v, Bx (32 * K + 6) v → ‖w - x i - lat g v‖ ≤ 2 * ℓ → φ v ∉ R := fun v hv hd => by
    refine hA _ ⟨e, fun a => ?_⟩
    rw [← hw]
    have h1 := hφ v hv
    have h2 : |ρ * Q (φ v, a) - x (φ v) a| ≤ ρ := by
      have h3 := (hx (φ v, a)).le
      rw [cc_unc] at h3
      have e1 : ρ * Q (φ v, a) - x (φ v) a = -(ρ * (x (φ v) a / ρ - Q (φ v, a))) := by field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos hρ]
      nlinarith
    have h4 : ‖x (φ v) - w‖ ≤ ℓ / 1000 + 2 * ℓ := by
      calc ‖x (φ v) - w‖ = ‖(x (φ v) - (x i + lat g v)) - (w - x i - lat g v)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 hd)
    have h5 := (abs_apply_le (x (φ v) - w) a).trans h4
    rw [PiLp.sub_apply] at h5
    calc |ρ * Q (φ v, a) - w a| = |(ρ * Q (φ v, a) - x (φ v) a) + (x (φ v) a - w a)| := by rw [sub_add_sub_cancel]
      _ ≤ ρ + (ℓ / 1000 + 2 * ℓ) := (abs_add_le _ _).trans (add_le_add h2 h5)
      _ ≤ 3 * ℓ := by linarith
  have a1 := abs_nonneg v₀.1
  have a2 := abs_nonneg v₀.2
  have b1 : Bx (32 * K + 6) v₀ := by constructor <;> push_cast at hv2 ⊢ <;> omega
  have b2 : Bx (32 * K + 6) (v₀ + (1, 0)) := by
    constructor
    · rw [Prod.fst_add]; refine (abs_add_le _ _).trans ?_; push_cast at hv2 ⊢; simp only [abs_one]; omega
    · rw [Prod.snd_add]; refine (abs_add_le _ _).trans ?_; push_cast at hv2 ⊢; simp only [abs_zero]; omega
  refine ⟨g, x i, φ, v₀, hgℓ, hφ0, near, hv2, fix _ b1 (hv₀.trans (by linarith)), fix _ b2 ?_⟩
  have e1 : w - x i - lat g (v₀ + (1, 0)) = (w - x i - lat g v₀) - g := by
    rw [lat_add, show lat g (1, 0) = g by simp [lat]]; abel
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [hgℓ]; linarith

/-- The pairs of adjacent sites in a box. -/
def edg (L : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (((Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L))).filter fun e =>
    (e.2 - e.1).1 ^ 2 + (e.2 - e.1).1 * (e.2 - e.1).2 + (e.2 - e.1).2 ^ 2 = 1

lemma mem_edg {L : ℕ} {e : (ℤ × ℤ) × (ℤ × ℤ)} : e ∈ edg L ↔ Bx L e.1 ∧ Bx L e.2 ∧
    (e.2 - e.1).1 ^ 2 + (e.2 - e.1).1 * (e.2 - e.1).2 + (e.2 - e.1).2 ^ 2 = 1 := by
  unfold edg Bx
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
  tauto

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

set_option maxHeartbeats 600000 in
/-- **The strain bound.** -/
theorem strain (hn : 2 < n) (hℓ : 0 < ℓ) {K : ℕ} (hK : 1 ≤ K) : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ {N : ℕ} {A : Sys N} {r₀ K₀ ρ : ℝ} {Λ : Set Plane}
    (_ : 0 < ρ) (_ : ρ ≤ ℓ / 2000) {R : Finset (Fin N)} {Q : Fin N × Fin 2 → ℤ} {τ : Fin 2 → ℤ}
    (_ : ∀ i, Anc ℓ K τ (3 * ℓ) (fun a => ρ * Q (i, a)) → i ∉ R)
    (_ : ∀ i ∈ R, ∃ x, KU ρ (unc Q) x ∧ A.Good n ℓ r₀ K₀ (32 * K + 6) Λ x i) {y : {i // i ∉ R} → Plane}
    (_ : KU ρ (labn R Q) y) {u u' : R → Plane} (_ : KU ρ (labs R Q) u) (_ : KU ρ (labs R Q) u') {E E' : ℝ}
    (_ : ∀ T : Finset (Fin N × Fin N), (∀ q ∈ T, q.1 ≠ q.2) → ∑ q ∈ T, S.w (glue R u y q.1 - glue R u y q.2) ≤ 2 * E)
    (_ : ∀ T : Finset (Fin N × Fin N), (∀ q ∈ T, q.1 ≠ q.2) → ∑ q ∈ T, S.w (glue R u' y q.1 - glue R u' y q.2) ≤ 2 * E'),
    ∑ i, ‖u i - u' i‖ ^ 2 ≤ CS * (E + E') := by
  classical
  obtain ⟨cq, hcq, hquad⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x : Plane, |‖x‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 → c * (‖x‖ ^ 2 / ℓ ^ 2 - 1) ^ 2 ≤ S.w x := S.quad
  obtain ⟨L, hL⟩ : ∃ L, L = 32 * K + 6 := ⟨_, rfl⟩
  obtain ⟨Kf, hKf⟩ := sep_ball (show 0 < ℓ / 2 by positivity) ((2 * L + 1) * ℓ)
  obtain ⟨M, hM⟩ : ∃ M, M = 16 * K + 2 := ⟨_, rfl⟩
  refine ⟨rigK ℓ M ^ 2 * cq⁻¹ * ((edg L).card * (Kf * 2)), by positivity, fun {N A r₀ K₀ ρ Λ} hρ hρℓ {R Q τ} hA hR {y} hy {u u'} hu hu' {E E'} hE hE' => ?_⟩
  rw [← hL] at hR
  have hRl := rl_of_good (by linarith) hℓ hρ hρℓ hR (fun k => (hy k).le)
  have hX := KK_glue hu hy
  have hX' := KK_glue hu' hy
  have X_mem : ∀ i : R, glue R u y i = u i := glue_mem u y
  have X'_mem : ∀ i : R, glue R u' y i = u' i := glue_mem u' y
  have X_not : ∀ j ∉ R, glue R u' y j = glue R u y j := fun j hj => by
    rw [show glue R u' y j = y ⟨j, hj⟩ from glue_not u' y ⟨j, hj⟩, show glue R u y j = y ⟨j, hj⟩ from glue_not u y ⟨j, hj⟩]
  obtain ⟨X, hXd⟩ : ∃ X, X = glue R u y := ⟨_, rfl⟩
  obtain ⟨X', hXd'⟩ : ∃ X', X' = glue R u' y := ⟨_, rfl⟩
  rw [← hXd] at hX hE X_mem X_not
  rw [← hXd'] at hX' hE' X'_mem X_not
  have sepX : ∀ i j : R, i ≠ j → ℓ / 2 ≤ ‖X i - X j‖ := fun i j hij => by
    have := hRl.sep u (fun k => (hu k).le) i (Sum.inl (j.1, 0)) fun h => hij (Subtype.ext (by
      have := congrArg Prod.fst (Sum.inl.inj h); exact this.symm))
    rw [pt_inl, map_zero, add_zero, ← hXd, ← X_mem] at this; exact this
  have sepX' : ∀ i j : R, i ≠ j → ℓ / 2 ≤ ‖X' i - X' j‖ := fun i j hij => by
    have := hRl.sep u' (fun k => (hu' k).le) i (Sum.inl (j.1, 0)) fun h => hij (Subtype.ext (by
      have := congrArg Prod.fst (Sum.inl.inj h); exact this.symm))
    rw [pt_inl, map_zero, add_zero, ← hXd', ← X'_mem] at this; exact this
  have ex : ∀ i : R, ∃ (g p : Plane) (φ : ℤ × ℤ → Fin N) (v₀ : ℤ × ℤ), ‖g‖ = ℓ ∧ φ 0 = i ∧
      (∀ v, Bx L v → ∀ X : Fin N → Plane, (∀ k, |cc ρ (unc Q) X k| ≤ 1) → ‖X (φ v) - (p + lat g v)‖ ≤ ℓ / 400) ∧
      |v₀.1| + |v₀.2| ≤ (M : ℕ) ∧ φ v₀ ∉ R ∧ φ (v₀ + (1, 0)) ∉ R := fun i => by
    obtain ⟨x, hx, hg⟩ := hR i i.2
    rw [hL] at hg ⊢
    rw [hM]
    exact patch_of_good hℓ hK hρ hρℓ hA hx hg
  choose g p φ v₀ hg hφ0 hφ hv₀ hf0 hf1 using ex
  have hl2 : 0 < ℓ ^ 2 := by positivity
  -- lengths of the edges
  have len : ∀ (Z : Fin N → Plane), (∀ k, |cc ρ (unc Q) Z k| ≤ 1) → ∀ i, ∀ e ∈ edg L,
      |‖Z (φ i e.2) - Z (φ i e.1)‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 := fun Z hZ i e he => by
    obtain ⟨h1, h2, h3⟩ := mem_edg.mp he
    have a1 := hφ i _ h1 Z hZ
    have a2 := hφ i _ h2 Z hZ
    have h4 : ‖lat (g i) (e.2 - e.1)‖ = ℓ := by
      have h := norm_lat_sq (g i) (e.2 - e.1)
      have h5 : (((e.2 - e.1).1 : ℝ) ^ 2 + (e.2 - e.1).1 * (e.2 - e.1).2 + ((e.2 - e.1).2 : ℝ) ^ 2) = 1 := by exact_mod_cast h3
      rw [h5, mul_one, hg i] at h
      exact (sq_eq_sq₀ (norm_nonneg _) hℓ.le).mp h
    have h6 : ‖Z (φ i e.2) - Z (φ i e.1) - lat (g i) (e.2 - e.1)‖ ≤ ℓ / 200 := by
      have e1 : Z (φ i e.2) - Z (φ i e.1) - lat (g i) (e.2 - e.1) = (Z (φ i e.2) - (p i + lat (g i) e.2)) - (Z (φ i e.1) - (p i + lat (g i) e.1)) := by
        rw [lat_sub]; abel
      rw [e1]; exact (norm_sub_le _ _).trans (by linarith)
    have h7 := abs_norm_sub_norm_le (Z (φ i e.2) - Z (φ i e.1)) (lat (g i) (e.2 - e.1))
    rw [h4] at h7
    obtain ⟨h8, h9⟩ := abs_le.mp (h7.trans h6)
    obtain ⟨t, ht⟩ : ∃ t, t = ‖Z (φ i e.2) - Z (φ i e.1)‖ := ⟨_, rfl⟩
    rw [← ht] at h8 h9 ⊢
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hl2, div_le_iff₀ hl2]
    constructor <;> nlinarith
  have ne0 : ∀ (Z : Fin N → Plane), (∀ k, |cc ρ (unc Q) Z k| ≤ 1) → ∀ i, ∀ e ∈ edg L, Z (φ i e.2) - Z (φ i e.1) ≠ 0 := fun Z hZ i e he h0 => by
    have := len Z hZ i e he
    rw [h0, norm_zero] at this
    norm_num at this
  have w0 : ∀ (Z : Fin N → Plane), (∀ k, |cc ρ (unc Q) Z k| ≤ 1) → ∀ i, ∀ e ∈ edg L, 0 ≤ S.w (Z (φ i e.2) - Z (φ i e.1)) :=
    fun Z hZ i e he => S.w_nonneg (ne0 Z hZ i e he)
  have cX : ∀ k, |cc ρ (unc Q) X k| ≤ 1 := fun k => (hX k).le
  have cX' : ∀ k, |cc ρ (unc Q) X' k| ≤ 1 := fun k => (hX' k).le
  -- one particle
  have one : ∀ i : R, ‖u i - u' i‖ ^ 2 ≤ rigK ℓ M ^ 2 * (cq⁻¹ * ∑ e ∈ edg L, (S.w (X (φ i e.2) - X (φ i e.1)) + S.w (X' (φ i e.2) - X' (φ i e.1)))) := by
    intro i
    obtain ⟨Sg, hSg⟩ : ∃ Sg, Sg = cq⁻¹ * ∑ e ∈ edg L, (S.w (X (φ i e.2) - X (φ i e.1)) + S.w (X' (φ i e.2) - X' (φ i e.1))) := ⟨_, rfl⟩
    have Sg0 : 0 ≤ Sg := by
      rw [hSg]; exact mul_nonneg (inv_pos.mpr hcq).le (Finset.sum_nonneg fun e he => add_nonneg (w0 X cX i e he) (w0 X' cX' i e he))
    have hbx : ∀ v, Bx (M + 2) v → Bx L (v₀ i + v) := fun v hv => by
      have h1 := hv₀ i
      have a1 := abs_nonneg (v₀ i).1
      have a2 := abs_nonneg (v₀ i).2
      obtain ⟨h2, h3⟩ := hv
      constructor
      · rw [Prod.fst_add]; refine (abs_add_le _ _).trans ?_; push_cast at h2 ⊢; omega
      · rw [Prod.snd_add]; refine (abs_add_le _ _).trans ?_; push_cast at h3 ⊢; omega
    have sg : ∀ (Z : Fin N → Plane), (∀ k, |cc ρ (unc Q) Z k| ≤ 1) → (∀ e ∈ edg L, cq⁻¹ * S.w (Z (φ i e.2) - Z (φ i e.1)) ≤ Sg) → ∀ e ∈ edg L,
        |‖Z (φ i e.2) - Z (φ i e.1)‖ ^ 2 / ℓ ^ 2 - 1| ≤ √Sg := fun Z hZ hS e he => by
      refine Real.abs_le_sqrt (le_trans ?_ (hS e he))
      rw [inv_mul_eq_div, le_div_iff₀ hcq, mul_comm]
      exact hquad _ (len Z hZ i e he)
    have b1 : ∀ e ∈ edg L, cq⁻¹ * S.w (X (φ i e.2) - X (φ i e.1)) ≤ Sg := fun e he => by
      rw [hSg]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hcq).le
      refine le_trans ?_ (Finset.single_le_sum (fun e he => add_nonneg (w0 X cX i e he) (w0 X' cX' i e he)) he)
      exact le_add_of_nonneg_right (w0 X' cX' i e he)
    have b2 : ∀ e ∈ edg L, cq⁻¹ * S.w (X' (φ i e.2) - X' (φ i e.1)) ≤ Sg := fun e he => by
      rw [hSg]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hcq).le
      refine le_trans ?_ (Finset.single_le_sum (fun e he => add_nonneg (w0 X cX i e he) (w0 X' cX' i e he)) he)
      exact le_add_of_nonneg_left (w0 X cX i e he)
    have hs' : ∀ v w, Bx (M + 2) v → Bx (M + 2) w → (w - v).1 ^ 2 + (w - v).1 * (w - v).2 + (w - v).2 ^ 2 = 1 →
        |‖X (φ i (v₀ i + w)) - X (φ i (v₀ i + v))‖ ^ 2 / ℓ ^ 2 - 1| ≤ √Sg ∧
        |‖X' (φ i (v₀ i + w)) - X' (φ i (v₀ i + v))‖ ^ 2 / ℓ ^ 2 - 1| ≤ √Sg := fun v w hv hw hvw => by
      have he : ((v₀ i + v, v₀ i + w) : (ℤ × ℤ) × (ℤ × ℤ)) ∈ edg L := by
        refine mem_edg.mpr ⟨hbx v hv, hbx w hw, ?_⟩
        have e1 : v₀ i + w - (v₀ i + v) = w - v := by abel
        simp only
        rw [e1]; exact hvw
      exact ⟨sg X cX b1 (v₀ i + v, v₀ i + w) he, sg X' cX' b2 (v₀ i + v, v₀ i + w) he⟩
    have rg := patch_rigid hℓ (hg i) (z := fun v => X (φ i (v₀ i + v))) (z' := fun v => X' (φ i (v₀ i + v))) (x₀ := p i + lat (g i) (v₀ i))
      (ω := ℓ / 200) (σ := √Sg) (M := M) (by linarith) (fun v hv => by
        have := hφ i _ (hbx v hv) X cX
        rw [lat_add, ← add_assoc] at this
        refine this.trans (by linarith)) (fun v _ => (cell_dist' hρ cX' cX _).trans (by linarith)) (Real.sqrt_nonneg _)
      hs'
      (by simp only [add_zero]; exact X_not _ (hf0 i)) (X_not _ (hf1 i)) M le_rfl (-v₀ i) (by
        rw [Prod.fst_neg, Prod.snd_neg, abs_neg, abs_neg]; exact hv₀ i)
    have r1 := rg.1
    simp only [add_neg_cancel] at r1
    rw [hφ0 i, X'_mem, X_mem, norm_sub_rev] at r1
    calc ‖u i - u' i‖ ^ 2 ≤ (rigK ℓ M * √Sg) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) r1 2
      _ = rigK ℓ M ^ 2 * Sg := by rw [mul_pow, Real.sq_sqrt Sg0]
      _ = _ := by rw [hSg]
  -- the sum over the particles for one edge
  have fib : ∀ (Z : Fin N → Plane), (∀ k, |cc ρ (unc Q) Z k| ≤ 1) → (∀ i j : R, i ≠ j → ℓ / 2 ≤ ‖Z i - Z j‖) → ∀ E₀ : ℝ,
      (∀ T : Finset (Fin N × Fin N), (∀ q ∈ T, q.1 ≠ q.2) → ∑ q ∈ T, S.w (Z q.1 - Z q.2) ≤ 2 * E₀) → ∀ e ∈ edg L,
      ∑ i : R, S.w (Z (φ i e.2) - Z (φ i e.1)) ≤ Kf * (2 * E₀) := fun Z hZ hs E₀ hE₀ e he => by
    have h1 := sum_fiber_le (T := (Finset.univ : Finset R)) (h := fun i => (φ i e.2, φ i e.1)) (K := Kf)
      (G := fun q => S.w (Z q.1 - Z q.2)) (fun q _ => by
        refine hKf _ (fun i : R => Z i) (Z q.1) (fun i _ j _ hij => hs i j hij) fun i hi => ?_
        have h2 := (Finset.mem_filter.mp hi).2
        rw [← h2]
        have hb := (mem_edg.mp he).2.1
        have a1 := hφ i _ hb Z hZ
        have a2 := hφ i 0 (by constructor <;> simp) Z hZ
        rw [hφ0 i, show lat (g i) 0 = 0 by simp [lat], add_zero] at a2
        have a3 : ‖lat (g i) e.2‖ ≤ 2 * L * ℓ := by
          refine (norm_lat_le _ _).trans ?_
          rw [hg i]
          refine mul_le_mul_of_nonneg_right ?_ hℓ.le
          have h5 : |(e.2.1 : ℝ)| ≤ L := by exact_mod_cast hb.1
          have h6 : |(e.2.2 : ℝ)| ≤ L := by exact_mod_cast hb.2
          linarith
        have e1 : Z i - Z (φ i e.2) = (Z i - p i) - (Z (φ i e.2) - (p i + lat (g i) e.2)) - lat (g i) e.2 := by abel
        simp only
        rw [e1]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        linarith) (fun q hq => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
        exact w0 Z hZ i e he)
    refine h1.trans (mul_le_mul_of_nonneg_left (hE₀ _ fun q hq h0 => ?_) (Nat.cast_nonneg _))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    simp only at h0
    exact ne0 Z hZ i e he (by rw [h0, sub_self])
  calc ∑ i, ‖u i - u' i‖ ^ 2 ≤ ∑ i : R, rigK ℓ M ^ 2 * (cq⁻¹ * ∑ e ∈ edg L, (S.w (X (φ i e.2) - X (φ i e.1)) + S.w (X' (φ i e.2) - X' (φ i e.1)))) :=
        Finset.sum_le_sum fun i _ => one i
    _ = rigK ℓ M ^ 2 * cq⁻¹ * ∑ e ∈ edg L, (∑ i : R, S.w (X (φ i e.2) - X (φ i e.1)) + ∑ i : R, S.w (X' (φ i e.2) - X' (φ i e.1))) := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib]
    _ ≤ rigK ℓ M ^ 2 * cq⁻¹ * ∑ _e ∈ edg L, (Kf * (2 * E) + Kf * (2 * E')) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (by positivity)
        exact add_le_add (fib X cX sepX E hE e he) (fib X' cX' sepX' E' hE' e he)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Sys

end LJ.Low