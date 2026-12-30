import LJLocal.StatementPoint
import LJLocal.HexExact

/-!
# Sets with lattice distances and six neighbours everywhere are lattices
-/

open Set

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat)

lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma rotP_rot6 (θ : ℝ) (v : Plane) : rotP θ (rot6 v) = rot6 (rotP θ v) := by
  apply plane_ext
  · rw [rotP_apply0, rot6_apply0, rot6_apply0, rot6_apply1, rotP_apply0, rotP_apply1]; ring
  · rw [rotP_apply1, rot6_apply1, rot6_apply0, rot6_apply1, rotP_apply0, rotP_apply1]; ring

lemma rot6_ev : rot6 (ev (1, 0)) = ev (0, 1) := by
  apply plane_ext
  · rw [rot6_apply0, ev_apply0, ev_apply0, ev_apply1]; push_cast; ring
  · rw [rot6_apply1, ev_apply1, ev_apply0, ev_apply1]; push_cast; ring

lemma ev_eq (p : ℤ × ℤ) : ev p = (p.1 : ℝ) • ev (1, 0) + (p.2 : ℝ) • ev (0, 1) := by
  apply plane_ext
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ev_apply0, ev_apply0, ev_apply0]
    simp only [smul_eq_mul]; push_cast; ring
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ev_apply1, ev_apply1, ev_apply1]
    simp only [smul_eq_mul]; push_cast; ring

/-- Every vector of length `a` is a rotated copy of `(a, 0)`. -/
lemma exists_rotP {u : Plane} (hu : ‖u‖ = aLJ) : ∃ θ, rotP θ (ev (1, 0)) = u := by
  have ha := aLJ_pos
  have h1 : (u 0 / aLJ) ^ 2 + (u 1 / aLJ) ^ 2 = 1 := by
    have h2 := norm_sq_coord u
    rw [hu] at h2
    field_simp
    linarith
  set z : ℂ := ⟨u 0 / aLJ, u 1 / aLJ⟩ with hz
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_mk]; linarith
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [this, one_pow])
  have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hz1]; exact one_ne_zero
  refine ⟨z.arg, ?_⟩
  have hc : Real.cos z.arg = u 0 / aLJ := by rw [Complex.cos_arg hz0, hz1, div_one]
  have hs : Real.sin z.arg = u 1 / aLJ := by rw [Complex.sin_arg, hz1, div_one]
  apply plane_ext
  · rw [rotP_apply0, ev_apply0, ev_apply1, hc, hs]; push_cast; field_simp; ring
  · rw [rotP_apply1, ev_apply0, ev_apply1, hc, hs]; push_cast; field_simp; ring

/-- The six vectors of a regular hexagon. -/
noncomputable def hexv (u : Plane) : Fin 6 → Plane :=
  ![u, rot6 u, rot6 u - u, -u, -rot6 u, u - rot6 u]

lemma hexv_neg (u : Plane) (k : Fin 6) : hexv u (k + 3) = -hexv u k := by
  fin_cases k <;> simp [hexv]

/-- Hexagons of vectors of a hexagon. -/
lemma hexv_hexv (u : Plane) (k : Fin 6) : ∃ j, hexv (hexv u k) j = u := by
  have h := rot6_rot6 u
  fin_cases k
  · exact ⟨0, rfl⟩
  · refine ⟨5, ?_⟩
    change rot6 u - rot6 (rot6 u) = u
    rw [h]; abel
  · refine ⟨4, ?_⟩
    change -rot6 (rot6 u - u) = u
    rw [map_sub, h]; abel
  · exact ⟨3, neg_neg u⟩
  · refine ⟨2, ?_⟩
    change rot6 (-rot6 u) - -rot6 u = u
    rw [map_neg, h]; abel
  · refine ⟨1, ?_⟩
    change rot6 (u - rot6 u) = u
    rw [map_sub, h]; abel

lemma eq_of_norm_sub_sq {u w : Plane} (h : ‖w‖ ^ 2 + ‖u‖ ^ 2 - 2 * inner ℝ w u = 0) : w = u := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real]
  linarith

lemma hexNat_ne_two (p : ℤ × ℤ) : hexNat p ≠ 2 := by
  intro h
  have h1 := OAI.SharpPlanar.hexNat_coe p
  rw [h] at h1
  obtain ⟨m, n⟩ := p
  simp only [OAI.SharpPlanar.hexForm] at h1
  have h2 : (m ^ 2 + m * n + n ^ 2) % 4 = 2 := by omega
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm <;> rcases hn with hn | hn | hn | hn <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hm, hn] at h2

/-- Two vectors of length `a` whose difference has a lattice length. -/
lemma mem_hexv {u w : Plane} (hu : ‖u‖ = aLJ) (hw : ‖w‖ = aLJ) {p : ℤ × ℤ}
    (h : ‖w - u‖ = ‖ev p‖) : ∃ k, w = hexv u k := by
  have ha := aLJ_pos
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  set I := inner ℝ u w with hI
  set c := cross u w with hc
  have e1 : aLJ ^ 2 * hexNat p = 2 * aLJ ^ 2 - 2 * I := by
    have h1 := norm_ev_sq p
    rw [← h, norm_sub_sq_real, hw, hu, real_inner_comm] at h1
    linarith
  have e2 : c ^ 2 = aLJ ^ 4 - I ^ 2 := by
    have := cross_sq u w
    rw [hu, hw] at this
    rw [hc, this]; ring
  have hr : inner ℝ w (rot6 u) = I / 2 + √3 / 2 * c := inner_rot6 u w
  have hwu : inner ℝ w u = I := real_inner_comm _ _
  have hru : ‖rot6 u‖ = aLJ := by rw [LinearIsometryEquiv.norm_map, hu]
  have huu : inner ℝ u u = aLJ ^ 2 := by rw [real_inner_self_eq_norm_sq, hu]
  have hur : inner ℝ u (rot6 u) = aLJ ^ 2 / 2 := by
    rw [inner_rot6, huu, cross]; ring
  have hn : hexNat p ≤ 4 := by
    have h1 : aLJ ^ 2 * (hexNat p : ℝ) ≤ aLJ ^ 2 * 4 := by
      have : I ^ 2 ≤ aLJ ^ 4 := by nlinarith [sq_nonneg c]
      have := abs_le_of_sq_le_sq' (show I ^ 2 ≤ (aLJ ^ 2) ^ 2 by rw [← pow_mul]; exact this)
        (by positivity)
      linarith [this.1]
    exact_mod_cast le_of_mul_le_mul_left h1 (by positivity)
  have hcase : hexNat p = 0 ∨ hexNat p = 1 ∨ hexNat p = 3 ∨ hexNat p = 4 := by
    have := hexNat_ne_two p; omega
  have hsub : ‖rot6 u - u‖ ^ 2 = aLJ ^ 2 := by
    rw [norm_sub_sq_real, hru, hu, real_inner_comm, hur]; ring
  rcases hcase with h0 | h0 | h0 | h0 <;> rw [h0] at e1 <;> push_cast at e1
  · refine ⟨0, eq_of_norm_sub_sq ?_⟩
    change ‖w‖ ^ 2 + ‖u‖ ^ 2 - 2 * inner ℝ w u = 0
    rw [hw, hu, hwu]; linarith
  · have hI2 : I = aLJ ^ 2 / 2 := by linarith
    have hc2 : (c - √3 / 2 * aLJ ^ 2) * (c + √3 / 2 * aLJ ^ 2) = 0 := by
      rw [hI2] at e2; linear_combination e2 - aLJ ^ 4 / 4 * h3
    rcases mul_eq_zero.mp hc2 with hc3 | hc3
    · refine ⟨1, eq_of_norm_sub_sq ?_⟩
      change ‖w‖ ^ 2 + ‖rot6 u‖ ^ 2 - 2 * inner ℝ w (rot6 u) = 0
      rw [hw, hru, hr, hI2, sub_eq_zero.mp hc3]; linear_combination -aLJ ^ 2 / 2 * h3
    · refine ⟨5, eq_of_norm_sub_sq ?_⟩
      change ‖w‖ ^ 2 + ‖u - rot6 u‖ ^ 2 - 2 * inner ℝ w (u - rot6 u) = 0
      rw [hw, norm_sub_rev, hsub, inner_sub_right, hwu, hr, hI2, eq_neg_of_add_eq_zero_left hc3]
      linear_combination -aLJ ^ 2 / 2 * h3
  · have hI2 : I = -(aLJ ^ 2 / 2) := by linarith
    have hc2 : (c - √3 / 2 * aLJ ^ 2) * (c + √3 / 2 * aLJ ^ 2) = 0 := by
      rw [hI2] at e2; linear_combination e2 - aLJ ^ 4 / 4 * h3
    rcases mul_eq_zero.mp hc2 with hc3 | hc3
    · refine ⟨2, eq_of_norm_sub_sq ?_⟩
      change ‖w‖ ^ 2 + ‖rot6 u - u‖ ^ 2 - 2 * inner ℝ w (rot6 u - u) = 0
      rw [hw, hsub, inner_sub_right, hwu, hr, hI2, sub_eq_zero.mp hc3]
      linear_combination -aLJ ^ 2 / 2 * h3
    · refine ⟨4, eq_of_norm_sub_sq ?_⟩
      change ‖w‖ ^ 2 + ‖-rot6 u‖ ^ 2 - 2 * inner ℝ w (-rot6 u) = 0
      rw [hw, norm_neg, hru, inner_neg_right, hr, hI2, eq_neg_of_add_eq_zero_left hc3]
      linear_combination -aLJ ^ 2 / 2 * h3
  · refine ⟨3, eq_of_norm_sub_sq ?_⟩
    change ‖w‖ ^ 2 + ‖-u‖ ^ 2 - 2 * inner ℝ w (-u) = 0
    rw [hw, norm_neg, hu, inner_neg_right, hwu]; linarith

/-- Distances of lattice type and six neighbours at every point force a lattice. -/
theorem eq_latConf (S : Config) (hne : S.1.Nonempty)
    (hd : ∀ x ∈ S.1, ∀ y ∈ S.1, ∃ p, ‖y - x‖ = ‖ev p‖)
    (h7 : ∀ x ∈ S.1, {y ∈ S.1 | ‖y - x‖ ≤ 1.2 * aLJ}.ncard = 7) :
    ∃ θ u, S = latConf θ u := by
  classical
  have ha := aLJ_pos
  -- neighbours have distance `a`
  have hnb : ∀ x ∈ S.1, ∀ y ∈ S.1, y ≠ x → ‖y - x‖ ≤ 1.2 * aLJ → ‖y - x‖ = aLJ := by
    intro x hx y hy hyx h
    obtain ⟨p, hp⟩ := hd x hx y hy
    have h1 := norm_ev_sq p
    rw [← hp] at h1
    have h2 : ‖y - x‖ ^ 2 ≤ (1.2 * aLJ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h3 : 0 < ‖y - x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx)) 2
    rw [h1] at h2 h3
    have h4 : (hexNat p : ℝ) < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.mp hc) (sq_nonneg aLJ)
      nlinarith [pow_pos ha 2]
    have h5 : (0 : ℝ) < hexNat p := pos_of_mul_pos_right h3 (sq_nonneg _)
    have h6 : hexNat p = 1 := by
      have a1 : hexNat p < 2 := by exact_mod_cast h4
      have a2 : 0 < hexNat p := by exact_mod_cast h5
      omega
    rw [h6, Nat.cast_one, mul_one] at h1
    exact (pow_left_inj₀ (norm_nonneg _) ha.le two_ne_zero).mp h1
  -- hexagons are complete
  have hhex : ∀ x ∈ S.1, ∀ y ∈ S.1, ‖y - x‖ = aLJ → ∀ k, x + hexv (y - x) k ∈ S.1 := by
    intro x hx y hy hxy k
    set T := {z ∈ S.1 | ‖z - x‖ ≤ 1.2 * aLJ} with hT
    have hTf : T.Finite := by
      refine Set.finite_of_ncard_ne_zero ?_
      rw [hT, h7 x hx]; norm_num
    set H : Finset Plane := insert x (Finset.univ.image fun k => x + hexv (y - x) k) with hH
    have hsub : T ⊆ H := by
      rintro z ⟨hz, hzx⟩
      rw [hH, Finset.coe_insert, mem_insert_iff]
      by_cases e : z = x
      · exact Or.inl e
      · right
        obtain ⟨p, hp⟩ := hd y hy z hz
        obtain ⟨j, hj⟩ := mem_hexv (u := y - x) (w := z - x) hxy (hnb x hx z hz e hzx) (p := p)
          (by rw [← hp]; congr 1; abel)
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨j, Finset.mem_univ _, by rw [← hj]; abel⟩
    have hcard : H.card ≤ 7 := (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))
    have hTH : hTf.toFinset = H := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => hsub (hTf.mem_toFinset.mp hz)) ?_
      rw [← Set.ncard_eq_toFinset_card T hTf, hT, h7 x hx]
      exact hcard
    have hk : x + hexv (y - x) k ∈ H := by
      rw [hH, Finset.mem_insert]; right
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    rw [← hTH, hTf.mem_toFinset] at hk
    exact hk.1
  -- a first bond
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, hne₀, hy₀'⟩ : ∃ y ∈ S.1, y ≠ x₀ ∧ ‖y - x₀‖ ≤ 1.2 * aLJ := by
    by_contra hcon
    push Not at hcon
    have h1 : {y ∈ S.1 | ‖y - x₀‖ ≤ 1.2 * aLJ} ⊆ {x₀} := by
      rintro y ⟨hy, h2⟩
      by_contra hne
      exact absurd h2 (not_le.mpr (hcon y hy hne))
    have h2 := Set.ncard_le_ncard h1
    rw [h7 x₀ hx₀, Set.ncard_singleton] at h2
    omega
  set u₀ := y₀ - x₀ with hu₀
  have hun : ‖u₀‖ = aLJ := hnb x₀ hx₀ y₀ hy₀ hne₀ hy₀'
  have hnh : ∀ k, ‖hexv u₀ k‖ = aLJ := by
    have h1 : ‖rot6 u₀‖ = aLJ := by rw [LinearIsometryEquiv.norm_map, hun]
    have h2 : ‖rot6 u₀ - u₀‖ = aLJ := by
      rw [← rot6_rot6, LinearIsometryEquiv.norm_map, h1]
    intro k
    fin_cases k
    · exact hun
    · exact h1
    · exact h2
    · exact (norm_neg _).trans hun
    · exact (norm_neg _).trans h1
    · exact (norm_sub_rev _ _).trans h2
  -- propagation
  have hstep : ∀ z, (z ∈ S.1 ∧ z + u₀ ∈ S.1) → ∀ k,
      (z + hexv u₀ k ∈ S.1 ∧ z + hexv u₀ k + u₀ ∈ S.1) := by
    rintro z ⟨h1, h2⟩ k
    have h3 : z + hexv u₀ k ∈ S.1 := by
      have := hhex z h1 (z + u₀) h2 (by rw [add_sub_cancel_left, hun]) k
      rwa [add_sub_cancel_left] at this
    refine ⟨h3, ?_⟩
    obtain ⟨j, hj⟩ := hexv_hexv u₀ k
    have h4 := hhex (z + hexv u₀ k) h3 z h1 (by
      rw [show z - (z + hexv u₀ k) = -hexv u₀ k by abel, norm_neg, hnh]) (j + 3)
    rw [show z - (z + hexv u₀ k) = -hexv u₀ k by abel, hexv_neg] at h4
    have h5 : hexv (-hexv u₀ k) j = -u₀ := by
      have hl : ∀ (v : Plane) (j : Fin 6), hexv (-v) j = -hexv v j := by
        intro v j
        fin_cases j <;> simp [hexv, map_neg] <;> abel
      rw [hl, hj]
    rwa [h5, neg_neg] at h4
  have hP0 : x₀ ∈ S.1 ∧ x₀ + u₀ ∈ S.1 := ⟨hx₀, by rwa [hu₀, add_sub_cancel]⟩
  have hgen : ∀ (v : Plane) (k : Fin 6), hexv u₀ k = v →
      ∀ z, (z ∈ S.1 ∧ z + u₀ ∈ S.1) → ∀ m : ℤ,
        (z + (m : ℝ) • v ∈ S.1 ∧ z + (m : ℝ) • v + u₀ ∈ S.1) := by
    intro v k hk z hz m
    induction m using Int.induction_on with
    | zero => simpa using hz
    | succ n ih =>
      have := hstep _ ih k
      rw [hk] at this
      have e : z + (((n : ℤ) + 1 : ℤ) : ℝ) • v = z + ((n : ℤ) : ℝ) • v + v := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rwa [e]
    | pred n ih =>
      have := hstep _ ih (k + 3)
      rw [hexv_neg, hk] at this
      have e : z + ((-(n : ℤ) - 1 : ℤ) : ℝ) • v = z + ((-(n : ℤ) : ℤ) : ℝ) • v + -v := by
        push_cast; rw [sub_smul, one_smul]; abel
      rwa [e]
  have hall : ∀ p : ℤ × ℤ, x₀ + ((p.1 : ℝ) • u₀ + (p.2 : ℝ) • rot6 u₀) ∈ S.1 := by
    intro p
    have := (hgen (rot6 u₀) 1 rfl _ (hgen u₀ 0 rfl x₀ hP0 p.1) p.2).1
    rwa [add_assoc] at this
  obtain ⟨θ, hθ⟩ := exists_rotP hun
  have hlat : ∀ p, rotP θ (ev p) = (p.1 : ℝ) • u₀ + (p.2 : ℝ) • rot6 u₀ := by
    intro p
    rw [ev_eq, map_add, map_smul, map_smul, hθ, ← rot6_ev, rotP_rot6, hθ]
  refine ⟨θ, (rotP θ).symm x₀, Subtype.ext ?_⟩
  have hform : ∀ p, rotP θ (triPoint aLJ p + (rotP θ).symm x₀) =
      x₀ + ((p.1 : ℝ) • u₀ + (p.2 : ℝ) • rot6 u₀) := by
    intro p
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, add_comm]
    congr 1
    exact hlat p
  ext s
  constructor
  · intro hs
    obtain ⟨p, hp⟩ := exists_near_lattice ((rotP θ).symm (s - x₀))
    have hy := hall p
    set y := x₀ + ((p.1 : ℝ) • u₀ + (p.2 : ℝ) • rot6 u₀) with hydef
    have h1 : ‖s - y‖ ≤ 2 / 3 * aLJ := by
      have e : s - y = rotP θ ((rotP θ).symm (s - x₀) - ev p) := by
        rw [map_sub, LinearIsometryEquiv.apply_symm_apply, hlat, hydef]; abel
      rw [e, LinearIsometryEquiv.norm_map]; exact hp
    have h2 : s = y := by
      by_contra hne
      have := hnb y hy s hs hne (by linarith)
      linarith
    refine ⟨p, ?_⟩
    change rotP θ (triPoint aLJ p + (rotP θ).symm x₀) = s
    rw [hform, h2]
  · rintro ⟨p, rfl⟩
    change rotP θ (triPoint aLJ p + (rotP θ).symm x₀) ∈ S.1
    rw [hform]
    exact hall p

end LJ.Local
