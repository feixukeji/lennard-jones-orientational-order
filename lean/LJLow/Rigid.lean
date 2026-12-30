import LJLow.Struct
import LJLow.Taylor

/-!
# Rigidity of a patch of the crystal

Two configurations which are close to the same patch of the lattice, and which coincide at two adjacent
sites, differ at the other sites at most by a multiple of the errors of the bond lengths.
-/

open Set

namespace LJ.Low

open LJ LJ.Local

lemma tri_solve {ℓ : ℝ} (hℓ : 0 < ℓ) {A B d : Plane} (hA : ‖A‖ = ℓ) (hB : ‖B‖ = ℓ) (hAB : ‖A - B‖ = ℓ) :
    ℓ * ‖d‖ ≤ 2 * (|inner ℝ A d| + |inner ℝ B d|) := by
  have a1 : A 0 ^ 2 + A 1 ^ 2 = ℓ ^ 2 := by rw [← norm_two, hA]
  have a2 : B 0 ^ 2 + B 1 ^ 2 = ℓ ^ 2 := by rw [← norm_two, hB]
  have a3 : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = ℓ ^ 2 := by
    rw [← hAB, norm_two]; simp only [PiLp.sub_apply]
  have a4 : A 0 * B 0 + A 1 * B 1 = ℓ ^ 2 / 2 := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = inner ℝ A d := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = inner ℝ B d := ⟨_, rfl⟩
  rw [← hα, ← hβ]
  rw [inner_two] at hα hβ
  have cr : (A 0 * B 1 - A 1 * B 0) ^ 2 = 3 / 4 * ℓ ^ 4 := by
    have : (A 0 * B 1 - A 1 * B 0) ^ 2 = (A 0 ^ 2 + A 1 ^ 2) * (B 0 ^ 2 + B 1 ^ 2) - (A 0 * B 0 + A 1 * B 1) ^ 2 := by ring
    rw [this, a1, a2, a4]; ring
  have id1 : (A 0 * B 1 - A 1 * B 0) ^ 2 * ‖d‖ ^ 2 = α ^ 2 * (B 0 ^ 2 + B 1 ^ 2) - 2 * (α * β) * (A 0 * B 0 + A 1 * B 1) +
      β ^ 2 * (A 0 ^ 2 + A 1 ^ 2) := by
    rw [norm_two, hα, hβ]; ring
  rw [cr, a1, a2, a4] at id1
  have hl2 : 0 < ℓ ^ 2 := by positivity
  have id2 : ℓ ^ 2 * ‖d‖ ^ 2 = 4 / 3 * (α ^ 2 - α * β + β ^ 2) := by
    refine mul_left_cancel₀ hl2.ne' ?_
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : -(α * β) ≤ |α| * |β| := by rw [← abs_mul]; linarith [neg_abs_le (α * β)]
  have h2 := sq_abs α
  have h3 := sq_abs β
  have h4 : 0 ≤ |α| * |β| := by positivity
  have e1 : (ℓ * ‖d‖) ^ 2 = 4 / 3 * (α ^ 2 - α * β + β ^ 2) := by rw [← id2]; ring
  have e2 : (2 * (|α| + |β|)) ^ 2 = 4 * (α ^ 2 + 2 * (|α| * |β|) + β ^ 2) := by rw [← h2, ← h3]; ring
  rw [e1, e2]
  nlinarith [sq_nonneg α, sq_nonneg β]

/-- One edge. -/
lemma edge_step {ℓ : ℝ} (hℓ : 0 < ℓ) {A a c a' c' : Plane} {ω σ : ℝ} (hω : ω ≤ ℓ / 100) (hA : ‖A‖ = ℓ)
    (h1 : ‖c - a - A‖ ≤ ω) (ha : ‖a' - a‖ ≤ ω) (hc : ‖c' - c‖ ≤ ω)
    (s1 : |‖c - a‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ) (s2 : |‖c' - a'‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ) :
    |inner ℝ A (c' - c)| ≤ 2 * ℓ * ‖a' - a‖ + ℓ ^ 2 * σ + ℓ / 40 * ‖c' - c‖ := by
  obtain ⟨da, hda⟩ : ∃ da, da = a' - a := ⟨_, rfl⟩
  obtain ⟨dc, hdc⟩ : ∃ dc, dc = c' - c := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = c - a := ⟨_, rfl⟩
  have e1 : c' - a' = u + (dc - da) := by rw [hda, hdc, hu]; abel
  rw [e1] at s2
  rw [← hu] at s1 h1
  rw [← hda] at ha ⊢
  rw [← hdc] at hc ⊢
  have hu1 : ‖u‖ ≤ ℓ + ω := by
    calc ‖u‖ = ‖(u - A) + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ _ := by rw [hA]; linarith
  have hsq : ‖u + (dc - da)‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u (dc - da) + ‖dc - da‖ ^ 2 := norm_add_sq_real _ _
  have hl2 : 0 < ℓ ^ 2 := by positivity
  have t1 : |‖u‖ ^ 2 - ℓ ^ 2| ≤ ℓ ^ 2 * σ := by
    have : ‖u‖ ^ 2 - ℓ ^ 2 = ℓ ^ 2 * (‖u‖ ^ 2 / ℓ ^ 2 - 1) := by field_simp
    rw [this, abs_mul, abs_of_pos hl2]; exact mul_le_mul_of_nonneg_left s1 hl2.le
  have t2 : |‖u + (dc - da)‖ ^ 2 - ℓ ^ 2| ≤ ℓ ^ 2 * σ := by
    have : ‖u + (dc - da)‖ ^ 2 - ℓ ^ 2 = ℓ ^ 2 * (‖u + (dc - da)‖ ^ 2 / ℓ ^ 2 - 1) := by field_simp
    rw [this, abs_mul, abs_of_pos hl2]; exact mul_le_mul_of_nonneg_left s2 hl2.le
  obtain ⟨X, hX⟩ : ∃ X, X = ‖dc‖ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖da‖ := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact norm_nonneg _
  have Y0 : 0 ≤ Y := by rw [hY]; exact norm_nonneg _
  have q1 : ‖dc - da‖ ≤ X + Y := by rw [hX, hY]; exact norm_sub_le _ _
  rw [← hX] at hc ⊢
  rw [← hY] at ha ⊢
  have q2 : ‖dc - da‖ ^ 2 ≤ ℓ / 50 * (X + Y) := by
    calc ‖dc - da‖ ^ 2 ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) q1 2
      _ = (X + Y) * (X + Y) := pow_two _
      _ ≤ ℓ / 50 * (X + Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have q3 : |inner ℝ u da| ≤ (ℓ + ω) * Y := by
    refine (abs_real_inner_le_norm u da).trans ?_
    rw [← hY]; exact mul_le_mul_of_nonneg_right hu1 Y0
  have q4 : |inner ℝ (u - A) dc| ≤ ω * X := by
    refine (abs_real_inner_le_norm _ dc).trans ?_
    rw [← hX]; exact mul_le_mul_of_nonneg_right h1 X0
  have e2 : inner ℝ A dc = inner ℝ u (dc - da) + inner ℝ u da - inner ℝ (u - A) dc := by
    rw [inner_sub_right, inner_sub_left]; ring
  have q5 : |2 * inner ℝ u (dc - da)| ≤ 2 * (ℓ ^ 2 * σ) + ℓ / 50 * (X + Y) := by
    have e3 : 2 * inner ℝ u (dc - da) = (‖u + (dc - da)‖ ^ 2 - ℓ ^ 2) - (‖u‖ ^ 2 - ℓ ^ 2) - ‖dc - da‖ ^ 2 := by rw [hsq]; ring
    rw [e3]
    rw [abs_le] at t1 t2 ⊢
    have := sq_nonneg ‖dc - da‖
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  have q6 : ω * X ≤ ℓ / 100 * X := mul_le_mul_of_nonneg_right hω X0
  have q7 : ω * Y ≤ ℓ / 100 * Y := mul_le_mul_of_nonneg_right hω Y0
  have q8 : 0 ≤ ℓ * Y := by positivity
  have q9 : 0 ≤ ℓ * X := by positivity
  rw [e2]
  rw [abs_le] at q3 q4 q5 ⊢
  constructor <;> linarith [q3.1, q3.2, q4.1, q4.2, q5.1, q5.2]

/-- One triangle. -/
lemma tri_step {ℓ : ℝ} (hℓ : 0 < ℓ) {A B a b c a' b' c' : Plane} {ω σ K : ℝ} (hω : ω ≤ ℓ / 100) (hA : ‖A‖ = ℓ)
    (hB : ‖B‖ = ℓ) (hAB : ‖A - B‖ = ℓ) (h1 : ‖c - a - A‖ ≤ ω) (h2 : ‖c - b - B‖ ≤ ω)
    (ha : ‖a' - a‖ ≤ ω) (hb : ‖b' - b‖ ≤ ω) (hc : ‖c' - c‖ ≤ ω)
    (s1 : |‖c - a‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ) (s2 : |‖c' - a'‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ)
    (s3 : |‖c - b‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ) (s4 : |‖c' - b'‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ)
    (ka : ‖a' - a‖ ≤ K * σ) (kb : ‖b' - b‖ ≤ K * σ) : ‖c' - c‖ ≤ (20 * K + 8 * ℓ) * σ := by
  have e1 := edge_step hℓ hω hA h1 ha hc s1 s2
  have e2 := edge_step hℓ hω hB h2 hb hc s3 s4
  have e3 := tri_solve hℓ (d := c' - c) hA hB hAB
  have k1 := mul_le_mul_of_nonneg_left ka hℓ.le
  have k2 := mul_le_mul_of_nonneg_left kb hℓ.le
  have σ0 : 0 ≤ σ := (abs_nonneg _).trans s1
  have p1 : 0 ≤ ℓ * (K * σ) := (mul_nonneg hℓ.le (norm_nonneg _)).trans k1
  have p2 : 0 ≤ ℓ ^ 2 * σ := by positivity
  refine le_of_mul_le_mul_left ?_ hℓ
  have e4 : ℓ * ((20 * K + 8 * ℓ) * σ) = 20 * (ℓ * (K * σ)) + 8 * (ℓ ^ 2 * σ) := by ring
  rw [e4]
  linarith

/-- The constants for the propagation of the estimate. -/
noncomputable def rigK (ℓ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 20 * (20 * (20 * rigK ℓ k + 8 * ℓ) + 8 * ℓ) + 8 * ℓ

lemma rigK_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ k, 0 ≤ rigK ℓ k
  | 0 => le_rfl
  | k + 1 => by have := rigK_nonneg hℓ k; rw [rigK]; positivity

/-- The box of sites with coordinates at most `k`. -/
def Bx (k : ℕ) (v : ℤ × ℤ) : Prop := |v.1| ≤ k ∧ |v.2| ≤ k

/-- **Rigidity of a patch.** -/
theorem patch_rigid {ℓ : ℝ} (hℓ : 0 < ℓ) {g : Plane} (hg : ‖g‖ = ℓ) {z z' : ℤ × ℤ → Plane} {x₀ : Plane} {ω σ : ℝ}
    (hω : ω ≤ ℓ / 100) {M : ℕ} (hz : ∀ v, Bx (M + 2) v → ‖z v - (x₀ + lat g v)‖ ≤ ω / 2)
    (hd : ∀ v, Bx (M + 2) v → ‖z' v - z v‖ ≤ ω) (hσ : 0 ≤ σ)
    (hs : ∀ v w, Bx (M + 2) v → Bx (M + 2) w → (w - v).1 ^ 2 + (w - v).1 * (w - v).2 + (w - v).2 ^ 2 = 1 →
      |‖z w - z v‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ ∧ |‖z' w - z' v‖ ^ 2 / ℓ ^ 2 - 1| ≤ σ)
    (h0 : z' 0 = z 0) (h1 : z' (1, 0) = z (1, 0)) :
    ∀ k : ℕ, k ≤ M → ∀ v : ℤ × ℤ, |v.1| + |v.2| ≤ k → ‖z' v - z v‖ ≤ rigK ℓ k * σ ∧
      ‖z' (v.1 + 1, v.2) - z (v.1 + 1, v.2)‖ ≤ rigK ℓ k * σ := by
  -- one step
  have unit : ∀ u : ℤ × ℤ, u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2 = 1 → ‖lat g u‖ = ℓ := fun u hu => by
    have h := norm_lat_sq g u
    have h2 : ((u.1 : ℝ) ^ 2 + u.1 * u.2 + (u.2 : ℝ) ^ 2) = 1 := by exact_mod_cast hu
    rw [h2, mul_one, hg] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hℓ.le).mp h
  have step : ∀ a b c : ℤ × ℤ, Bx (M + 2) a → Bx (M + 2) b → Bx (M + 2) c →
      (c - a).1 ^ 2 + (c - a).1 * (c - a).2 + (c - a).2 ^ 2 = 1 → (c - b).1 ^ 2 + (c - b).1 * (c - b).2 + (c - b).2 ^ 2 = 1 →
      (b - a).1 ^ 2 + (b - a).1 * (b - a).2 + (b - a).2 ^ 2 = 1 → ∀ K, ‖z' a - z a‖ ≤ K * σ → ‖z' b - z b‖ ≤ K * σ →
      ‖z' c - z c‖ ≤ (20 * K + 8 * ℓ) * σ := by
    intro a b c ha hb hc uca ucb uba K ka kb
    have near : ∀ v w, Bx (M + 2) v → Bx (M + 2) w → ‖z w - z v - lat g (w - v)‖ ≤ ω := fun v w hv hw => by
      have e : z w - z v - lat g (w - v) = (z w - (x₀ + lat g w)) - (z v - (x₀ + lat g v)) := by rw [lat_sub]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      linarith [hz v hv, hz w hw]
    refine tri_step hℓ (A := lat g (c - a)) (B := lat g (c - b)) hω (unit _ uca) (unit _ ucb) ?_ (near a c ha hc) (near b c hb hc)
      (hd a ha) (hd b hb) (hd c hc) (hs a c ha hc uca).1 (hs a c ha hc uca).2 (hs b c hb hc ucb).1 (hs b c hb hc ucb).2 ka kb
    rw [← lat_sub, show c - a - (c - b) = b - a by abel]
    exact unit _ uba
  intro k
  induction k with
  | zero =>
    intro _ v hv
    have h2 := abs_nonneg v.1
    have h3 := abs_nonneg v.2
    have hv' : |v.1| + |v.2| ≤ 0 := by exact_mod_cast hv
    have v1 : v.1 = 0 := abs_eq_zero.mp (by omega)
    have v2 : v.2 = 0 := abs_eq_zero.mp (by omega)
    have hv0 : v = 0 := Prod.ext v1 v2
    rw [rigK, zero_mul, v1, v2, hv0, h0, zero_add, h1]
    simp
  | succ k ih =>
    intro hk v hv
    have ih' := ih (by omega)
    by_cases hv' : |v.1| + |v.2| ≤ k
    · -- monotone
      obtain ⟨i1, i2⟩ := ih' v hv'
      have hm : rigK ℓ k * σ ≤ rigK ℓ (k + 1) * σ := by
        refine mul_le_mul_of_nonneg_right ?_ hσ
        have := rigK_nonneg hℓ k
        rw [rigK]; linarith
      exact ⟨i1.trans hm, i2.trans hm⟩
    have K0 := rigK_nonneg hℓ k
    obtain ⟨K, hK⟩ : ∃ K, K = rigK ℓ k := ⟨_, rfl⟩
    rw [← hK] at ih' K0
    rw [rigK, ← hK]
    push_cast at hv
    have hkM : (k : ℤ) + 1 ≤ M := by exact_mod_cast hk
    obtain ⟨p, q⟩ := v
    simp only at hv hv' ⊢
    have m1 : K * σ ≤ (20 * K + 8 * ℓ) * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
    have m2 : (20 * K + 8 * ℓ) * σ ≤ (20 * (20 * K + 8 * ℓ) + 8 * ℓ) * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
    have m3 : (20 * (20 * K + 8 * ℓ) + 8 * ℓ) * σ ≤ (20 * (20 * (20 * K + 8 * ℓ) + 8 * ℓ) + 8 * ℓ) * σ :=
      mul_le_mul_of_nonneg_right (by linarith) hσ
    have b1 := le_abs_self p
    have b2 := neg_abs_le p
    have b3 := le_abs_self q
    have b4 := neg_abs_le q
    have bx : ∀ p' q' : ℤ, |p' - p| ≤ 1 → |q' - q| ≤ 1 → Bx (M + 2) (p', q') := fun p' q' h1 h2 => by
      rw [abs_le] at h1 h2
      constructor <;> push_cast <;> rw [abs_le] <;> constructor <;> omega
    have bx' : ∀ p' q' : ℤ, |p' - p| ≤ 1 → |q' - q| ≤ 1 → Bx (M + 2) (p' , q') := bx
    -- the four directions
    rcases lt_trichotomy q 0 with hq | hq | hq
    · -- from `(p, q + 1)`
      have hq1 : |q + 1| = |q| - 1 := by rw [abs_of_neg hq, abs_of_nonpos (by omega)]; ring
      obtain ⟨i1, i2⟩ := ih' (p, q + 1) (by simp only; rw [hq1]; omega)
      simp only at i1 i2
      have s1 := step (p, q + 1) (p + 1, q + 1) (p + 1, q) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
        (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
        (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) K i1 i2
      have s2 := step (p, q + 1) (p + 1, q) (p, q) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
        (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
        (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) _ (i1.trans m1) s1
      exact ⟨s2.trans m3, s1.trans (m2.trans m3)⟩
    · -- horizontal
      subst hq
      rcases lt_trichotomy p 0 with hp | hp | hp
      · have hp1 : |p + 1| = |p| - 1 := by rw [abs_of_neg hp, abs_of_nonpos (by omega)]; ring
        obtain ⟨i1, i2⟩ := ih' (p + 1, 0) (by simp only; rw [hp1]; rw [abs_zero] at hv ⊢; omega)
        simp only at i1 i2
        have bx2 : Bx (M + 2) (p + 1 + 1, 0) := by
          simp only [abs_zero, add_zero] at hv hv'
          constructor <;> push_cast <;> rw [abs_le] <;> constructor <;> omega
        have s1 := step (p + 1, 0) (p + 1 + 1, 0) (p + 1, 1) (bx _ _ (by simp) (by simp)) bx2
          (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
          (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) K i1 i2
        have s2 := step (p + 1, 0) (p + 1, 1) (p, 1) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
          (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
          (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) _ (i1.trans m1) s1
        have s3 := step (p + 1, 0) (p, 1) (p, 0) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
          (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
          (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) _ (i1.trans (m1.trans m2)) s2
        exact ⟨s3, i1.trans (m1.trans (m2.trans m3))⟩
      · subst hp; simp at hv'
      · have hp1 : |p - 1| = |p| - 1 := by rw [abs_of_pos hp, abs_of_nonneg (by omega)]
        obtain ⟨i1, i2⟩ := ih' (p - 1, 0) (by simp only; rw [hp1]; rw [abs_zero] at hv ⊢; omega)
        simp only [sub_add_cancel] at i1 i2
        have s1 := step (p - 1, 0) (p, 0) (p - 1, 1) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
          (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
          (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) K i1 i2
        have s2 := step (p, 0) (p - 1, 1) (p, 1) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
          (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
          (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) _ (i2.trans m1) s1
        have s3 := step (p, 0) (p, 1) (p + 1, 0) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
          (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
          (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) _ (i2.trans (m1.trans m2)) s2
        exact ⟨i2.trans (m1.trans (m2.trans m3)), s3⟩
    · -- from `(p, q - 1)`
      have hq1 : |q - 1| = |q| - 1 := by rw [abs_of_pos hq, abs_of_nonneg (by omega)]
      obtain ⟨i1, i2⟩ := ih' (p, q - 1) (by simp only; rw [hq1]; omega)
      simp only at i1 i2
      have s1 := step (p, q - 1) (p + 1, q - 1) (p, q) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
        (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
        (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) K i1 i2
      have s2 := step (p + 1, q - 1) (p, q) (p + 1, q) (bx _ _ (by simp) (by simp)) (bx _ _ (by simp) (by simp))
        (bx _ _ (by simp) (by simp)) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.fst_sub, Prod.snd_sub]; ring)
        (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) _ (i2.trans m1) s1
      exact ⟨s1.trans (m2.trans m3), s2.trans m3⟩

end LJ.Low