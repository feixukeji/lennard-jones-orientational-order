import LJLocal.Packing
import LJ.Lattice

/-!
# Geometry of approximately hexagonal points
-/

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff hexNat_pos)

/-- Lattice vector of spacing `a`. -/
noncomputable abbrev ev (p : ℤ × ℤ) : Plane := triPoint aLJ p

lemma ev_apply0 (p : ℤ × ℤ) : ev p 0 = aLJ * ((p.1 : ℝ) + (p.2 : ℝ) / 2) := by
  simp [ev, triPoint]

lemma ev_apply1 (p : ℤ × ℤ) : ev p 1 = aLJ * (Real.sqrt 3 / 2 * (p.2 : ℝ)) := by
  simp [ev, triPoint]

lemma ev_lin (α β : ℤ) (u w : ℤ × ℤ) :
    ev (α • u + β • w) = (α : ℝ) • ev u + (β : ℝ) • ev w := by
  ext i
  fin_cases i <;> simp [ev, triPoint] <;> ring

lemma ev_add (p q : ℤ × ℤ) : ev (p + q) = ev p + ev q := by
  simpa using ev_lin 1 1 p q

lemma ev_sub (p q : ℤ × ℤ) : ev (p - q) = ev p - ev q := by
  simpa [sub_eq_add_neg] using ev_lin 1 (-1) p q

lemma ev_neg (p : ℤ × ℤ) : ev (-p) = -ev p := by
  simpa using ev_lin (-1) 0 p 0

lemma norm_ev_sq (p : ℤ × ℤ) : ‖ev p‖ ^ 2 = aLJ ^ 2 * hexNat p := norm_triPoint_sq aLJ p

lemma norm_ev_unit {p : ℤ × ℤ} (hp : p ∈ firstShell) : ‖ev p‖ = aLJ := by
  have h := norm_ev_sq p
  rw [(firstShell_iff p).mpr hp, Nat.cast_one, mul_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) aLJ_pos.le two_ne_zero).mp h

lemma aLJ_le_norm_ev {p : ℤ × ℤ} (hp : p ≠ 0) : aLJ ≤ ‖ev p‖ := by
  have h := norm_ev_sq p
  have h1 : (1 : ℝ) ≤ hexNat p := by exact_mod_cast hexNat_pos hp
  refine (pow_le_pow_iff_left₀ aLJ_pos.le (norm_nonneg _) two_ne_zero).mp ?_
  rw [h]
  exact le_mul_of_one_le_right (sq_nonneg _) h1

lemma mem_shell_of_norm {p : ℤ × ℤ} (h : ‖ev p‖ = aLJ) : p ∈ firstShell := by
  rw [← firstShell_iff]
  have h1 := norm_ev_sq p
  rw [h] at h1
  have ha : aLJ ^ 2 ≠ 0 := pow_ne_zero _ aLJ_pos.ne'
  have : (hexNat p : ℝ) = 1 := mul_left_cancel₀ ha (by rw [mul_one]; exact h1.symm)
  exact_mod_cast this

lemma inner_ev_adj {u w : ℤ × ℤ} (hu : u ∈ firstShell) (hw : w ∈ firstShell)
    (h : hexNat (u - w) = 1) : inner ℝ (ev u) (ev w) = aLJ ^ 2 / 2 := by
  have h1 := norm_sub_sq_real (ev u) (ev w)
  rw [← ev_sub, norm_ev_unit ((firstShell_iff _).mp h), norm_ev_unit hu, norm_ev_unit hw] at h1
  linarith

lemma norm_sq_adj {u w : ℤ × ℤ} (hu : u ∈ firstShell) (hw : w ∈ firstShell)
    (h : hexNat (u - w) = 1) (s t : ℝ) :
    ‖s • ev u + t • ev w‖ ^ 2 = aLJ ^ 2 * (s ^ 2 + s * t + t ^ 2) := by
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, norm_ev_unit hu, norm_ev_unit hw, real_inner_smul_left,
    real_inner_smul_right, inner_ev_adj hu hw h]
  ring

lemma det_adj : ∀ u ∈ firstShell, ∀ w ∈ firstShell, hexNat (u - w) = 1 →
    (u.1 * w.2 - u.2 * w.1) * (u.1 * w.2 - u.2 * w.1) = 1 := by decide +kernel

/-- Lattice symmetry taking one pair of adjacent unit vectors to another. -/
lemma exists_sym {u w u' w' : ℤ × ℤ} (hu : u ∈ firstShell) (hw : w ∈ firstShell)
    (hu' : u' ∈ firstShell) (hw' : w' ∈ firstShell) (h : hexNat (u - w) = 1)
    (h' : hexNat (u' - w') = 1) :
    ∃ (σ : Plane ≃ₗᵢ[ℝ] Plane) (M : ℤ × ℤ → ℤ × ℤ), (∀ c, σ (ev c) = ev (M c)) ∧
      M u = u' ∧ M w = w' ∧ (∀ c ∈ firstShell, M c ∈ firstShell) ∧
      (∀ c' ∈ firstShell, ∃ c ∈ firstShell, M c = c') := by
  set d : ℤ := u.1 * w.2 - u.2 * w.1 with hd
  have hdd : d * d = 1 := det_adj u hu w hw h
  have hdR : (d : ℝ) * d = 1 := by exact_mod_cast hdd
  -- real coordinates in the basis `ev (1,0)`, `ev (0,1)`
  set C1 : Plane → ℝ := fun z => z 0 / aLJ - z 1 / (aLJ * Real.sqrt 3) with hC1
  set C2 : Plane → ℝ := fun z => 2 * z 1 / (aLJ * Real.sqrt 3) with hC2
  set S : Plane → ℝ := fun z => d * (C1 z * w.2 - C2 z * w.1) with hS
  set T : Plane → ℝ := fun z => d * (u.1 * C2 z - u.2 * C1 z) with hT
  have ha := aLJ_pos.ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hcoord : ∀ c : ℤ × ℤ, C1 (ev c) = c.1 ∧ C2 (ev c) = c.2 := by
    intro c
    simp only [hC1, hC2, ev_apply0, ev_apply1]
    constructor
    · field_simp; ring
    · field_simp
  have hdecomp : ∀ z : Plane, z = S z • ev u + T z • ev w := by
    intro z
    have hdR' : (d : ℝ) = u.1 * w.2 - u.2 * w.1 := by rw [hd]; push_cast; ring
    have e1 : S z * u.1 + T z * w.1 = C1 z := by
      simp only [hS, hT]
      linear_combination (C1 z) * hdR - (d : ℝ) * C1 z * hdR'
    have e2 : S z * u.2 + T z * w.2 = C2 z := by
      simp only [hS, hT]
      linear_combination (C2 z) * hdR - (d : ℝ) * C2 z * hdR'
    ext i
    fin_cases i
    · change z 0 = S z * ev u 0 + T z * ev w 0
      rw [ev_apply0, ev_apply0]
      have : S z * (aLJ * ((u.1 : ℝ) + u.2 / 2)) + T z * (aLJ * ((w.1 : ℝ) + w.2 / 2)) =
          aLJ * (C1 z + C2 z / 2) := by rw [← e1, ← e2]; ring
      rw [this]
      simp only [hC1, hC2]
      field_simp
      ring
    · change z 1 = S z * ev u 1 + T z * ev w 1
      rw [ev_apply1, ev_apply1]
      have : S z * (aLJ * (Real.sqrt 3 / 2 * (u.2 : ℝ))) +
          T z * (aLJ * (Real.sqrt 3 / 2 * (w.2 : ℝ))) =
          aLJ * (Real.sqrt 3 / 2 * C2 z) := by rw [← e2]; ring
      rw [this]
      simp only [hC2]
      field_simp
  have Sadd : ∀ x y, S (x + y) = S x + S y := by
    intro x y; simp only [hS, hC1, hC2, PiLp.add_apply]; ring
  have Tadd : ∀ x y, T (x + y) = T x + T y := by
    intro x y; simp only [hT, hC1, hC2, PiLp.add_apply]; ring
  have Ssmul : ∀ (r : ℝ) x, S (r • x) = r * S x := by
    intro r x; simp only [hS, hC1, hC2, PiLp.smul_apply, smul_eq_mul]; ring
  have Tsmul : ∀ (r : ℝ) x, T (r • x) = r * T x := by
    intro r x; simp only [hT, hC1, hC2, PiLp.smul_apply, smul_eq_mul]; ring
  let σ0 : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => S z • ev u' + T z • ev w'
      map_add' := fun x y => by rw [Sadd, Tadd, add_smul, add_smul]; abel
      map_smul' := fun r x => by
        rw [Ssmul, Tsmul, RingHom.id_apply, smul_add, smul_smul, smul_smul] }
  have hnorm : ∀ z, ‖σ0 z‖ = ‖z‖ := by
    intro z
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    conv_rhs => rw [hdecomp z]
    change ‖S z • ev u' + T z • ev w'‖ ^ 2 = _
    rw [norm_sq_adj hu' hw' h', norm_sq_adj hu hw h]
  let σ1 : Plane →ₗᵢ[ℝ] Plane := ⟨σ0, hnorm⟩
  let σ : Plane ≃ₗᵢ[ℝ] Plane := σ1.toLinearIsometryEquiv rfl
  set α : ℤ × ℤ → ℤ := fun c => d * (c.1 * w.2 - c.2 * w.1) with hα
  set β : ℤ × ℤ → ℤ := fun c => d * (u.1 * c.2 - u.2 * c.1) with hβ
  have hSα : ∀ c, S (ev c) = α c := by
    intro c; simp only [hS, hα, (hcoord c).1, (hcoord c).2]; push_cast; ring
  have hTβ : ∀ c, T (ev c) = β c := by
    intro c; simp only [hT, hβ, (hcoord c).1, (hcoord c).2]; push_cast; ring
  set M : ℤ × ℤ → ℤ × ℤ := fun c => α c • u' + β c • w' with hM
  have hσ : ∀ c, σ (ev c) = ev (M c) := by
    intro c
    change S (ev c) • ev u' + T (ev c) • ev w' = ev (M c)
    rw [hSα, hTβ, hM, ev_lin]
  have hshell : ∀ c ∈ firstShell, M c ∈ firstShell := by
    intro c hc
    refine mem_shell_of_norm ?_
    rw [← hσ, σ.norm_map, norm_ev_unit hc]
  refine ⟨σ, M, hσ, ?_, ?_, hshell, ?_⟩
  · have a1 : α u = 1 := by simp only [hα]; rw [← hd]; exact hdd
    have b1 : β u = 0 := by
      simp only [hβ]; rw [show u.1 * u.2 - u.2 * u.1 = 0 by ring, mul_zero]
    simp only [hM, a1, b1, one_smul, zero_smul, add_zero]
  · have a1 : α w = 0 := by
      simp only [hα]; rw [show w.1 * w.2 - w.2 * w.1 = 0 by ring, mul_zero]
    have b1 : β w = 1 := by simp only [hβ]; rw [← hd]; exact hdd
    simp only [hM, a1, b1, one_smul, zero_smul, zero_add]
  · intro c' hc'
    have hz : ev (α (0, 0) • u + β (0, 0) • w) = ev (α (0, 0) • u + β (0, 0) • w) := rfl
    -- `σ` is surjective on the first shell
    have hsurj : Set.SurjOn M firstShell firstShell := by
      refine (Finset.surjOn_of_injOn_of_card_le M (fun c hc => hshell c hc) ?_ le_rfl)
      intro c1 h1 c2 h2 e
      have e' : σ (ev c1) = σ (ev c2) := by rw [hσ, hσ, e]
      have e'' := σ.injective e'
      by_contra hne
      have := aLJ_le_norm_ev (sub_ne_zero.mpr hne)
      rw [ev_sub, e'', sub_self, norm_zero] at this
      exact absurd this (not_le.mpr aLJ_pos)
    exact hsurj hc'

/-! ### Hexagonal points -/

/-- `y i` has exactly six neighbours within `1.3 a`, labelled by the unit vectors `p`, each
within `δ a` of `y i + Q (a p)`. -/
structure HexData {ι : Type*} (δ : ℝ) (y : ι → Plane) (i : ι) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (ν : ℤ × ℤ → ι) : Prop where
  near : ∀ p ∈ firstShell, ν p ≠ i ∧ ‖y (ν p) - y i - Q (ev p)‖ ≤ δ * aLJ
  cover : ∀ j, j ≠ i → ‖y j - y i‖ ≤ 13 / 10 * aLJ → ∃ p ∈ firstShell, ν p = j

def IsHex {ι : Type*} (δ : ℝ) (y : ι → Plane) (i : ι) : Prop := ∃ Q ν, HexData δ y i Q ν

namespace HexData

variable {ι : Type*} {δ : ℝ} {y : ι → Plane} {i : ι} {Q : Plane ≃ₗᵢ[ℝ] Plane} {ν : ℤ × ℤ → ι}

lemma norm_nbr (h : HexData δ y i Q ν) {p : ℤ × ℤ} (hp : p ∈ firstShell) :
    (1 - δ) * aLJ ≤ ‖y (ν p) - y i‖ ∧ ‖y (ν p) - y i‖ ≤ (1 + δ) * aLJ := by
  have h1 := (h.near p hp).2
  have h2 : ‖Q (ev p)‖ = aLJ := by rw [Q.norm_map, norm_ev_unit hp]
  have h3 := abs_norm_sub_norm_le (y (ν p) - y i) (Q (ev p))
  rw [h2] at h3
  have h4 := abs_le.mp (h3.trans h1)
  constructor <;> linarith [h4.1, h4.2]

lemma dist_lower (h : HexData δ y i Q ν) (hδ : δ ≤ 1 / 20) {j : ι} (hj : j ≠ i) :
    (1 - δ) * aLJ ≤ ‖y j - y i‖ := by
  by_cases hc : ‖y j - y i‖ ≤ 13 / 10 * aLJ
  · obtain ⟨p, hp, rfl⟩ := h.cover j hj hc
    exact (h.norm_nbr hp).1
  · have ha := aLJ_pos
    have h0 : (ev (1, 0)) = ev (1, 0) := rfl
    have hp : ((1, 0) : ℤ × ℤ) ∈ firstShell := by decide
    have h1 := (h.near _ hp).2
    have h2 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) ha
    have h3 := mul_le_mul_of_nonneg_right (show 1 - δ ≤ 13 / 10 by linarith) ha.le
    linarith [not_le.mp hc]

lemma nbr_within (h : HexData δ y i Q ν) (hδ : δ ≤ 1 / 20) {p : ℤ × ℤ} (hp : p ∈ firstShell) :
    ‖y (ν p) - y i‖ ≤ 13 / 10 * aLJ :=
  (h.norm_nbr hp).2.trans (mul_le_mul_of_nonneg_right (by linarith) aLJ_pos.le)

lemma delta_nonneg (h : HexData δ y i Q ν) : 0 ≤ δ :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.near (1, 0) (by decide)).2) aLJ_pos

lemma label_injOn (h : HexData δ y i Q ν) (hδ : δ ≤ 1 / 20) : Set.InjOn ν firstShell := by
  intro p hp q hq e
  by_contra hne
  have h1 := (h.near p hp).2
  have h2 := (h.near q hq).2
  rw [← e] at h2
  have h3 : ‖Q (ev p) - Q (ev q)‖ ≤ δ * aLJ + δ * aLJ := by
    have := norm_sub_le_norm_sub_add_norm_sub (Q (ev p)) (y (ν p) - y i) (Q (ev q))
    rw [norm_sub_rev (Q (ev p)) (y (ν p) - y i)] at this
    exact this.trans (add_le_add h1 h2)
  rw [← map_sub, Q.norm_map, ← ev_sub] at h3
  have h4 := (aLJ_le_norm_ev (sub_ne_zero.mpr hne)).trans h3
  have h5 := mul_le_mul_of_nonneg_right hδ aLJ_pos.le
  have h6 := aLJ_pos
  linarith

/-- The frames of two adjacent hexagonal points can be matched. -/
lemma align (h : HexData δ y i Q ν) (hδ : δ ≤ 1 / 20) {p : ℤ × ℤ} (hp : p ∈ firstShell)
    {Q₁ : Plane ≃ₗᵢ[ℝ] Plane} {ν₁ : ℤ × ℤ → ι} (h₁ : HexData δ y (ν p) Q₁ ν₁) :
    ∃ (Q' : Plane ≃ₗᵢ[ℝ] Plane) (ν' : ℤ × ℤ → ι), HexData δ y (ν p) Q' ν' ∧
      ∀ c ∈ firstShell, ‖Q' (ev c) - Q (ev c)‖ ≤ 5 * δ * aLJ := by
  have ha := aLJ_pos
  have hδ0 := h.delta_nonneg
  have hda : δ * aLJ ≤ 1 / 20 * aLJ := mul_le_mul_of_nonneg_right hδ ha.le
  have hrot : ∀ p ∈ firstShell, (-p.2, p.1 + p.2) ∈ firstShell ∧
      hexNat (p - (-p.2, p.1 + p.2)) = 1 ∧ -p ∈ firstShell ∧ (-p.2, p.1 + p.2) - p ∈ firstShell ∧
      hexNat ((-p) - ((-p.2, p.1 + p.2) - p)) = 1 := by decide +kernel
  obtain ⟨hq, hpq, hu, hw, huw⟩ := hrot p hp
  set q : ℤ × ℤ := (-p.2, p.1 + p.2) with hqdef
  have hqp : ‖ev q - ev p‖ = aLJ := by rw [← ev_sub]; exact norm_ev_unit hw
  -- the three points
  have hne : ν q ≠ ν p := by
    intro e
    have : q = p := h.label_injOn hδ hq hp e
    rw [this, sub_self, norm_zero] at hqp
    exact ha.ne hqp
  have hiy : i ≠ ν p := (h.near p hp).1.symm
  have e1 : ‖y i - y (ν p) - Q (ev (-p))‖ ≤ δ * aLJ := by
    rw [ev_neg, map_neg, sub_neg_eq_add, ← norm_neg]
    refine le_trans (le_of_eq ?_) (h.near p hp).2
    congr 1; abel
  have e2 : ‖y (ν q) - y (ν p) - Q (ev (q - p))‖ ≤ 2 * δ * aLJ := by
    have : y (ν q) - y (ν p) - Q (ev (q - p)) =
        (y (ν q) - y i - Q (ev q)) - (y (ν p) - y i - Q (ev p)) := by
      rw [ev_sub, map_sub]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith [(h.near q hq).2, (h.near p hp).2]
  have d1 : ‖y i - y (ν p)‖ ≤ 13 / 10 * aLJ := by
    rw [norm_sub_rev]; exact h.nbr_within hδ hp
  have d2 : ‖y (ν q) - y (ν p)‖ ≤ 13 / 10 * aLJ := by
    have h1 := norm_le_norm_add_norm_sub' (y (ν q) - y (ν p)) (Q (ev (q - p)))
    rw [Q.norm_map, norm_ev_unit hw] at h1
    linarith
  obtain ⟨m, hm, em⟩ := h₁.cover i hiy d1
  obtain ⟨m', hm', em'⟩ := h₁.cover (ν q) hne d2
  have f1 : ‖Q₁ (ev m) - Q (ev (-p))‖ ≤ 2 * δ * aLJ := by
    have h1 := (h₁.near m hm).2
    rw [em] at h1
    have := norm_sub_le_norm_sub_add_norm_sub (Q₁ (ev m)) (y i - y (ν p)) (Q (ev (-p)))
    rw [norm_sub_rev (Q₁ (ev m)) (y i - y (ν p))] at this
    linarith
  have f2 : ‖Q₁ (ev m') - Q (ev (q - p))‖ ≤ 3 * δ * aLJ := by
    have h1 := (h₁.near m' hm').2
    rw [em'] at h1
    have := norm_sub_le_norm_sub_add_norm_sub (Q₁ (ev m')) (y (ν q) - y (ν p)) (Q (ev (q - p)))
    rw [norm_sub_rev (Q₁ (ev m')) (y (ν q) - y (ν p))] at this
    linarith
  have hadj : hexNat (m - m') = 1 := by
    have g1 : ‖Q (ev (-p)) - Q (ev (q - p))‖ = aLJ := by
      rw [← map_sub, Q.norm_map, ← ev_sub]
      exact norm_ev_unit ((firstShell_iff _).mp huw)
    have g2 : ‖Q₁ (ev m) - Q₁ (ev m')‖ = ‖ev (m - m')‖ := by
      rw [← map_sub, Q₁.norm_map, ← ev_sub]
    have g3 := abs_norm_sub_norm_le (Q₁ (ev m) - Q₁ (ev m')) (Q (ev (-p)) - Q (ev (q - p)))
    have g4 : ‖Q₁ (ev m) - Q₁ (ev m') - (Q (ev (-p)) - Q (ev (q - p)))‖ ≤ 5 * δ * aLJ := by
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      linarith
    rw [g1, g2] at g3
    rw [g2.symm] at g3
    have g5 := abs_le.mp (g3.trans g4)
    rw [g2] at g5
    have g6 := norm_ev_sq (m - m')
    have l1 : 3 / 4 * aLJ ≤ ‖ev (m - m')‖ := by linarith [g5.1]
    have l2 : ‖ev (m - m')‖ ≤ 5 / 4 * aLJ := by linarith [g5.2]
    have s1 := pow_le_pow_left₀ (by positivity) l1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) l2 2
    rw [g6, mul_pow] at s1 s2
    have a2 : 0 < aLJ ^ 2 := by positivity
    have t1 : (1 : ℝ) / 2 < hexNat (m - m') := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.mp hc) a2.le
      nlinarith
    have t2 : (hexNat (m - m') : ℝ) < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.mp hc) a2.le
      nlinarith
    have n1 : 0 < hexNat (m - m') := by
      have : (0 : ℝ) < hexNat (m - m') := by linarith
      exact_mod_cast this
    have n2 : hexNat (m - m') < 2 := by exact_mod_cast t2
    omega
  obtain ⟨σ, M, hσ, Mu, Mw, Msh, Msurj⟩ := exists_sym hu hw hm hm' huw hadj
  refine ⟨σ.trans Q₁, fun c => ν₁ (M c), ⟨fun c hc => ?_, fun j hj hd => ?_⟩, fun c hc => ?_⟩
  · have := h₁.near (M c) (Msh c hc)
    refine ⟨this.1, ?_⟩
    rw [LinearIsometryEquiv.trans_apply, hσ]
    exact this.2
  · obtain ⟨c', hc', ec'⟩ := h₁.cover j hj hd
    obtain ⟨c, hc, ec⟩ := Msurj c' hc'
    exact ⟨c, hc, by change ν₁ (M c) = j; rw [ec, ec']⟩
  · have k1 : ‖(σ.trans Q₁) (ev (-p)) - Q (ev (-p))‖ ≤ 2 * δ * aLJ := by
      rw [LinearIsometryEquiv.trans_apply, hσ, Mu]; exact f1
    have k2 : ‖(σ.trans Q₁) (ev (q - p)) - Q (ev (q - p))‖ ≤ 3 * δ * aLJ := by
      rw [LinearIsometryEquiv.trans_apply, hσ, Mw]; exact f2
    have hdec : ∀ p ∈ firstShell, ∀ c ∈ firstShell,
        ∃ α ∈ ({-1, 0, 1} : Finset ℤ), ∃ β ∈ ({-1, 0, 1} : Finset ℤ),
          c = α • (-p) + β • ((-p.2, p.1 + p.2) - p) := by decide +kernel
    obtain ⟨α, hα, β, hβ, ec⟩ := hdec p hp c hc
    have habs : ∀ α ∈ ({-1, 0, 1} : Finset ℤ), |(α : ℝ)| ≤ 1 := by
      intro α hα
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with h | h | h <;> subst h <;> norm_num
    have : (σ.trans Q₁) (ev c) - Q (ev c) =
        (α : ℝ) • ((σ.trans Q₁) (ev (-p)) - Q (ev (-p))) +
        (β : ℝ) • ((σ.trans Q₁) (ev (q - p)) - Q (ev (q - p))) := by
      rw [ec, ev_lin]
      simp only [map_add, map_smul, smul_sub]
      abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have b1 := mul_le_mul (habs α hα) k1 (norm_nonneg _) zero_le_one
    have b2 := mul_le_mul (habs β hβ) k2 (norm_nonneg _) zero_le_one
    linarith

end HexData

/-! ### Directions -/

lemma exists_shell_inner {v : Plane} (hv : ‖v‖ = 1) :
    ∃ p ∈ firstShell, Real.sqrt 3 / 2 * aLJ ≤ inner ℝ (ev p) v := by
  have ha := aLJ_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hcd : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_coord, hv, one_pow]
  have hin : ∀ p : ℤ × ℤ, inner ℝ (ev p) v =
      aLJ * (((p.1 : ℝ) + p.2 / 2) * v 0 + Real.sqrt 3 / 2 * p.2 * v 1) := by
    intro p
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, ev_apply0, ev_apply1]
    ring
  -- reduce to a choice of signs
  have key : Real.sqrt 3 / 2 ≤ |v 0| ∨ Real.sqrt 3 / 2 ≤ |v 0| / 2 + Real.sqrt 3 / 2 * |v 1| := by
    by_cases h : Real.sqrt 3 / 2 ≤ |v 0|
    · exact Or.inl h
    refine Or.inr ?_
    have h' := not_le.mp h
    have c0 := abs_nonneg (v 0)
    have c1 := abs_nonneg (v 1)
    have e : |v 0| ^ 2 + |v 1| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hcd
    have : (Real.sqrt 3 - |v 0|) ^ 2 ≤ (Real.sqrt 3 * |v 1|) ^ 2 := by
      have : |v 1| ^ 2 = 1 - |v 0| ^ 2 := by linarith
      rw [mul_pow, h3, this]
      nlinarith [mul_nonneg c0 (show 0 ≤ Real.sqrt 3 / 2 - |v 0| by linarith)]
    have h4 := (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).mp this
    linarith
  rcases key with k | k
  · rcases le_total 0 (v 0) with s | s
    · refine ⟨(1, 0), by decide, ?_⟩
      rw [hin, mul_comm _ aLJ]
      rw [abs_of_nonneg s] at k
      refine mul_le_mul_of_nonneg_left (le_of_le_of_eq k ?_) ha.le
      push_cast; ring
    · refine ⟨(-1, 0), by decide, ?_⟩
      rw [hin, mul_comm _ aLJ]
      rw [abs_of_nonpos s] at k
      refine mul_le_mul_of_nonneg_left (le_of_le_of_eq k ?_) ha.le
      push_cast; ring
  · rcases le_total 0 (v 0) with s | s <;> rcases le_total 0 (v 1) with t | t
    · refine ⟨(0, 1), by decide, ?_⟩
      rw [hin, mul_comm _ aLJ]
      rw [abs_of_nonneg s, abs_of_nonneg t] at k
      refine mul_le_mul_of_nonneg_left (le_of_le_of_eq k ?_) ha.le
      push_cast; ring
    · refine ⟨(1, -1), by decide, ?_⟩
      rw [hin, mul_comm _ aLJ]
      rw [abs_of_nonneg s, abs_of_nonpos t] at k
      refine mul_le_mul_of_nonneg_left (le_of_le_of_eq k ?_) ha.le
      push_cast; ring
    · refine ⟨(-1, 1), by decide, ?_⟩
      rw [hin, mul_comm _ aLJ]
      rw [abs_of_nonpos s, abs_of_nonneg t] at k
      refine mul_le_mul_of_nonneg_left (le_of_le_of_eq k ?_) ha.le
      push_cast; ring
    · refine ⟨(0, -1), by decide, ?_⟩
      rw [hin, mul_comm _ aLJ]
      rw [abs_of_nonpos s, abs_of_nonpos t] at k
      refine mul_le_mul_of_nonneg_left (le_of_le_of_eq k ?_) ha.le
      push_cast; ring

/-- A hexagonal point has a neighbour in each open quadrant. -/
lemma HexData.exists_quadrant {ι : Type*} {δ : ℝ} {y : ι → Plane} {i : ι}
    {Q : Plane ≃ₗᵢ[ℝ] Plane} {ν : ℤ × ℤ → ι} (h : HexData δ y i Q ν) (hδ : δ ≤ 1 / 20)
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ p ∈ firstShell, 0 < s * (y (ν p) 0 - y i 0) ∧ 0 < t * (y (ν p) 1 - y i 1) ∧
      |y (ν p) 0 - y i 0| ≤ 21 / 20 * aLJ ∧ |y (ν p) 1 - y i 1| ≤ 21 / 20 * aLJ := by
  have ha := aLJ_pos
  have s2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have t2 : t ^ 2 = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  set r : ℝ := Real.sqrt 2 with hr
  have r2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < r := by positivity
  set v : Plane := !₂[s / r, t / r] with hv
  have hv0 : v 0 = s / r := by simp [hv]
  have hv1 : v 1 = t / r := by simp [hv]
  have hvn : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by
      rw [norm_sq_coord, hv0, hv1, div_pow, div_pow, s2, t2, r2]; norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [this, one_pow])
  obtain ⟨p, hp, hin⟩ := exists_shell_inner (v := Q.symm v) (by rw [Q.symm.norm_map, hvn])
  have hin' : Real.sqrt 3 / 2 * aLJ ≤ inner ℝ (Q (ev p)) v := by
    have := Q.inner_map_map (ev p) (Q.symm v)
    rw [Q.apply_symm_apply] at this
    rw [this]; exact hin
  set w := y (ν p) - y i with hw
  have herr := (h.near p hp).2
  have h1 : inner ℝ (Q (ev p)) v - δ * aLJ ≤ inner ℝ w v := by
    have h2 := abs_real_inner_le_norm (w - Q (ev p)) v
    rw [hvn, mul_one, inner_sub_left] at h2
    have := abs_le.mp (h2.trans herr)
    linarith [this.1]
  have h2 : inner ℝ w v = (s * w 0 + t * w 1) / r := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, hv0, hv1]
    ring
  have h3 : (173 : ℝ) / 200 ≤ Real.sqrt 3 / 2 := by
    have : (173 : ℝ) / 100 ≤ Real.sqrt 3 := by
      rw [show (173 : ℝ) / 100 = Real.sqrt ((173 / 100) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have h4 : (141 : ℝ) / 100 ≤ r := by
    rw [show (141 : ℝ) / 100 = Real.sqrt ((141 / 100) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h5 : 57 / 50 * aLJ ≤ s * w 0 + t * w 1 := by
    have h6 : (163 / 200) * aLJ ≤ inner ℝ w v := by
      have := mul_le_mul_of_nonneg_right h3 ha.le
      have := mul_le_mul_of_nonneg_right hδ ha.le
      linarith
    rw [h2, le_div_iff₀ r0] at h6
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 163 / 200 * aLJ by positivity)
    linarith
  have hnorm : ‖w‖ ≤ 21 / 20 * aLJ := by
    refine (h.norm_nbr hp).2.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  have c0 : |w 0| ≤ 21 / 20 * aLJ := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le w 0).trans hnorm
  have c1 : |w 1| ≤ 21 / 20 * aLJ := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le w 1).trans hnorm
  have d0 : s * w 0 ≤ 21 / 20 * aLJ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rcases hs with h | h <;> rw [h] <;> simpa using c0
  have d1 : t * w 1 ≤ 21 / 20 * aLJ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rcases ht with h | h <;> rw [h] <;> simpa using c1
  have e0 : w 0 = y (ν p) 0 - y i 0 := by simp [hw]
  have e1 : w 1 = y (ν p) 1 - y i 1 := by simp [hw]
  have f0 : 0 < s * w 0 := by linarith
  have f1 : 0 < t * w 1 := by linarith
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · exact e0 ▸ f0
  · exact e1 ▸ f1
  · exact e0 ▸ c0
  · exact e1 ▸ c1

/-! ### The nearest lattice point -/

lemma exists_near_lattice (z : Plane) : ∃ p : ℤ × ℤ, ‖z - ev p‖ ≤ 2 / 3 * aLJ := by
  have ha := aLJ_pos.ne'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : Real.sqrt 3 ≠ 0 := by positivity
  set c2 : ℝ := 2 * z 1 / (aLJ * Real.sqrt 3) with hc2
  set c1 : ℝ := z 0 / aLJ - z 1 / (aLJ * Real.sqrt 3) with hc1
  set p2 : ℤ := round c2 with hp2
  set t : ℝ := c2 - p2 with ht
  set p1 : ℤ := round (c1 + t / 2) with hp1
  set s : ℝ := c1 + t / 2 - p1 with hs
  refine ⟨(p1, p2), ?_⟩
  have ht2 : |t| ≤ 1 / 2 := abs_sub_round c2
  have hs2 : |s| ≤ 1 / 2 := abs_sub_round (c1 + t / 2)
  have e0 : (z - ev (p1, p2)) 0 = aLJ * s := by
    rw [PiLp.sub_apply, ev_apply0]
    simp only [hs, ht, hc1, hc2]
    field_simp
    ring
  have e1 : (z - ev (p1, p2)) 1 = aLJ * (Real.sqrt 3 / 2 * t) := by
    rw [PiLp.sub_apply, ev_apply1]
    simp only [ht, hc2]
    field_simp
  have hn : ‖z - ev (p1, p2)‖ ^ 2 ≤ (2 / 3 * aLJ) ^ 2 := by
    rw [norm_sq_coord, e0, e1]
    have a1 := pow_le_pow_left₀ (abs_nonneg _) ht2 2
    have a2 := pow_le_pow_left₀ (abs_nonneg _) hs2 2
    rw [sq_abs] at a1 a2
    have : (aLJ * s) ^ 2 + (aLJ * (Real.sqrt 3 / 2 * t)) ^ 2 =
        aLJ ^ 2 * (s ^ 2 + 3 / 4 * t ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, h3]; ring
    rw [this]
    nlinarith [sq_nonneg aLJ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by have := aLJ_pos; positivity) two_ne_zero).mp hn

/-! ### Walking -/

/-- From a hexagonal point one reaches a non-hexagonal point whose coordinate `α` differs by at
most `1.05 a`, by steps increasing the other coordinate `β`. -/
lemma walk {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : δ ≤ 1 / 20) (y : ι → Plane)
    (α β : Fin 2) (hαβ : (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0)) (i : ι) :
    ∃ j, ¬ IsHex δ y j ∧ |y j α - y i α| ≤ 21 / 20 * aLJ := by
  classical
  have ha := aLJ_pos
  have main : ∀ n : ℕ, ∀ k : ι, (Finset.univ.filter fun m => y k β < y m β).card = n →
      |y k α - y i α| ≤ 21 / 20 * aLJ →
      ∃ j, ¬ IsHex δ y j ∧ |y j α - y i α| ≤ 21 / 20 * aLJ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hn hk
      by_cases hex : IsHex δ y k
      swap
      · exact ⟨k, hex, hk⟩
      obtain ⟨Q, ν, h⟩ := hex
      -- choose the sign pointing back to the target
      obtain ⟨s, hs, hsk⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * (y k α - y i α) ≤ 0 := by
        rcases le_total (y k α - y i α) 0 with c | c
        · exact ⟨1, Or.inl rfl, by linarith⟩
        · exact ⟨-1, Or.inr rfl, by linarith⟩
      have hstep : ∃ p ∈ firstShell, 0 < s * (y (ν p) α - y k α) ∧
          0 < y (ν p) β - y k β ∧ |y (ν p) α - y k α| ≤ 21 / 20 * aLJ := by
        rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨p, hp, a1, a2, a3, _⟩ := h.exists_quadrant hδ hs (Or.inl rfl : (1:ℝ) = 1 ∨ _)
          exact ⟨p, hp, a1, by simpa using a2, a3⟩
        · obtain ⟨p, hp, a1, a2, _, a4⟩ := h.exists_quadrant hδ (Or.inl rfl : (1:ℝ) = 1 ∨ _) hs
          exact ⟨p, hp, a2, by simpa using a1, a4⟩
      obtain ⟨p, hp, b1, b2, b3⟩ := hstep
      have hk' : |y (ν p) α - y i α| ≤ 21 / 20 * aLJ := by
        have hb := abs_le.mp b3
        have hk2 := abs_le.mp hk
        rw [abs_le]
        rcases hs with rfl | rfl
        · rw [one_mul] at b1 hsk
          constructor <;> linarith [hb.1, hb.2, hk2.1, hk2.2]
        · rw [neg_one_mul] at b1 hsk
          constructor <;> linarith [hb.1, hb.2, hk2.1, hk2.2]
      refine ih _ ?_ (ν p) rfl hk'
      rw [← hn]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨ν p, ?_, ?_⟩
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by linarith⟩
        · rw [Finset.mem_filter]; exact fun c => lt_irrefl _ c.2
      · intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, by linarith [hm.2]⟩
  refine main _ i rfl ?_
  rw [sub_self, abs_zero]
  positivity

end LJ.Local
