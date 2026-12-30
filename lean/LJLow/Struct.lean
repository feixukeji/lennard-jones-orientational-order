import LJLow.Dom

/-!
# Structure of configurations of low energy in a square

If all points in the inner part of a square are hexagonal and all pair terms are small, then the
configuration is close to one piece of a triangular lattice in the whole inner part of the square.
The frames are transported along lattice paths which stay close to a segment.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LJ.Gen
open LJ.Local (rot6 lat eu rp HexAt Hexagonal lat_eu lat_sub norm_rp rp_sub)

lemma lat_add (g : Plane) (p q : ℤ × ℤ) : lat g (p + q) = lat g p + lat g q := by
  unfold LJ.Local.lat
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]; abel

lemma lat_smul (t : ℝ) (g : Plane) (p : ℤ × ℤ) : lat (t • g) p = t • lat g p := by
  unfold LJ.Local.lat
  rw [map_smul, smul_add, smul_comm t, smul_comm t]

lemma lat_sub_left (g h : Plane) (p : ℤ × ℤ) : lat (g - h) p = lat g p - lat h p := by
  unfold LJ.Local.lat
  rw [map_sub, smul_sub, smul_sub]; abel

lemma norm_lat_le (g : Plane) (p : ℤ × ℤ) : ‖lat g p‖ ≤ (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * ‖g‖ := by
  unfold LJ.Local.lat
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, rot6.norm_map, Real.norm_eq_abs, Real.norm_eq_abs]; ring

lemma norm_lat_sq (g : Plane) (p : ℤ × ℤ) :
    ‖lat g p‖ ^ 2 = ‖g‖ ^ 2 * ((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [norm_two, norm_two]
  unfold LJ.Local.lat
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LJ.Local.rot6_apply0, LJ.Local.rot6_apply1]
  linear_combination ((p.2 : ℝ) ^ 2 * (g 0 ^ 2 + g 1 ^ 2) / 4) * h3

lemma le_norm_lat (g : Plane) (p : ℤ × ℤ) : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * ‖g‖ ≤ 2 * ‖lat g p‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, norm_lat_sq]
  have h1 : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 ≤ 4 * ((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2) := by
    have h2 := neg_abs_le ((p.1 : ℝ) * p.2)
    rw [abs_mul] at h2
    have h3 := sq_abs (p.1 : ℝ)
    have h4 := sq_abs (p.2 : ℝ)
    nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g‖)]

/-- Transport of a frame along a lattice path near a segment. -/
lemma chain {κ : Type*} {τ : ℝ} (hτ : τ ≤ 1 / 50) {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}
    (h0 : HexAt τ y i ν) {C : Set Plane} (hC : Convex ℝ C) (hi : y i ∈ C) (v : ℤ × ℤ)
    (hv : y i + lat (y (ν 0) - y i) v ∈ C) (d : ℕ) (hd : d = v.1.natAbs + v.2.natAbs)
    (hex : ∀ j, (∃ c ∈ C, ‖y j - c‖ ≤ 101 / 100 * aLJ + 9 / 5 * τ * aLJ * (d * (d + 1))) →
      Hexagonal τ y j) :
    ∃ j, ‖y j - y i - lat (y (ν 0) - y i) v‖ ≤ 9 / 5 * τ * aLJ * (d * (d + 1)) := by
  have ha := aLJ_pos
  have hτ0 := h0.tau_nonneg
  have hg := h0.norm_le hτ 0
  set g := y (ν 0) - y i with hgd
  rcases Nat.eq_zero_or_pos d with h | hd0
  · have hv0 : v = 0 := by
      have h1 : v.1.natAbs = 0 := by omega
      have h2 : v.2.natAbs = 0 := by omega
      exact Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2)
    refine ⟨i, ?_⟩
    rw [hv0]; simp [LJ.Local.lat]; positivity
  obtain ⟨s1, hs1, e1⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ v.1 = s * v.1.natAbs := by
    rcases le_total 0 v.1 with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨s2, hs2, e2⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ v.2 = s * v.2.natAbs := by
    rcases le_total 0 v.2 with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  set I := v.1.natAbs with hI
  set J := v.2.natAbs with hJ
  have a1 : |(s1 : ℝ)| = 1 := by rcases hs1 with h | h <;> rw [h] <;> simp
  have a2 : |(s2 : ℝ)| = 1 := by rcases hs2 with h | h <;> rw [h] <;> simp
  obtain ⟨k1, hk1⟩ : ∃ k, eu k = (s1, 0) := by
    rcases hs1 with h | h <;> rw [h]
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k, eu k = (0, s2) := by
    rcases hs2 with h | h <;> rw [h]
    · exact ⟨1, rfl⟩
    · exact ⟨4, rfl⟩
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdIJ : (d : ℝ) = I + J := by exact_mod_cast hd
  -- points of the path are near the segment
  have hnear : ∀ t r : ℕ, t ≤ d → 2 * |(r : ℤ) * d - t * J| ≤ d → ∃ c ∈ C,
      ‖y i + lat g (s1 * ((t : ℤ) - r), s2 * r) - c‖ ≤ 101 / 100 * aLJ := by
    intro t r ht hr
    have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
    set x : ℝ := t / d with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hdr]; exact ht'
    refine ⟨(1 - x) • y i + x • (y i + lat g v), hC hi hv (by linarith) hx0 (by ring), ?_⟩
    have hr' : 2 * |(r : ℝ) * d - t * J| ≤ d := by exact_mod_cast hr
    have h1 : |(r : ℝ) - x * J| ≤ 1 / 2 := by
      have : (r : ℝ) - x * J = (r * d - t * J) / d := by rw [hx]; field_simp
      rw [this, abs_div, abs_of_pos hdr, div_le_iff₀ hdr]; linarith
    have h2 : y i + lat g (s1 * ((t : ℤ) - r), s2 * r) - ((1 - x) • y i + x • (y i + lat g v)) =
        ((s1 : ℝ) * (x * J - r)) • g + ((s2 : ℝ) * (r - x * J)) • rot6 g := by
      have e3 : (v.1 : ℝ) = s1 * I := by exact_mod_cast e1
      have e4 : (v.2 : ℝ) = s2 * J := by exact_mod_cast e2
      have e5 : (t : ℝ) = x * d := by rw [hx]; field_simp
      unfold LJ.Local.lat
      dsimp only
      push_cast
      rw [e3, e4, e5, hdIJ]
      module
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, rot6.norm_map, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, a1, a2,
      abs_sub_comm (x * J)]
    nlinarith [norm_nonneg g]
  -- the induction
  have key : ∀ t : ℕ, t ≤ d → ∃ r : ℕ, 2 * |(r : ℤ) * d - t * J| ≤ d ∧ ∃ (j : κ) (μ : Fin 6 → κ),
      HexAt τ y j μ ∧ ‖y j - y i - lat g (s1 * ((t : ℤ) - r), s2 * r)‖ ≤ 9 / 5 * τ * aLJ * (t * (t + 1)) ∧
      ‖(y (μ 0) - y j) - g‖ ≤ 18 / 5 * τ * aLJ * t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, by simp, i, ν, h0, ?_, ?_⟩
      · simp [LJ.Local.lat]
      · rw [← hgd, sub_self, norm_zero]; simp
    | succ t ih =>
      intro ht
      obtain ⟨r, hr, j, μ, h, e3, e4⟩ := ih (by omega)
      have hJd : (J : ℤ) ≤ d := by omega
      -- the choice of the next step
      obtain ⟨r', hr', k, hk⟩ : ∃ r' : ℕ, 2 * |(r' : ℤ) * d - (t + 1 : ℕ) * J| ≤ d ∧ ∃ k, eu k =
          ((s1 * (((t + 1 : ℕ) : ℤ) - r'), s2 * r') : ℤ × ℤ) - (s1 * ((t : ℤ) - r), s2 * r) := by
        have h1 := abs_le.mp (show |2 * ((r : ℤ) * d - t * J)| ≤ d by rw [abs_mul]; simpa using hr)
        have hJ0 : (0 : ℤ) ≤ J := by positivity
        by_cases hc : 2 * (((t : ℤ) + 1) * J - r * d) ≤ d
        · refine ⟨r, ?_, k1, ?_⟩
          · have : |2 * ((r : ℤ) * d - ((t + 1 : ℕ) : ℤ) * J)| ≤ d := by
              push_cast; rw [abs_le]; constructor <;> linarith
            rw [abs_mul] at this; simpa using this
          · rw [hk1]; refine Prod.ext ?_ ?_ <;> push_cast <;> simp <;> ring
        · refine ⟨r + 1, ?_, k2, ?_⟩
          · have : |2 * (((r + 1 : ℕ) : ℤ) * d - ((t + 1 : ℕ) : ℤ) * J)| ≤ d := by
              push_cast; rw [abs_le]; constructor <;> linarith
            rw [abs_mul] at this; simpa using this
          · rw [hk2]; refine Prod.ext ?_ ?_ <;> push_cast <;> simp <;> ring
      set p : ℤ × ℤ := (s1 * (((t + 1 : ℕ) : ℤ) - r'), s2 * r') with hp
      set p0 : ℤ × ℤ := (s1 * ((t : ℤ) - r), s2 * r) with hp0
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hta : 0 ≤ τ * aLJ := by positivity
      have hdist : ‖y (μ k) - y i - lat g p‖ ≤ 9 / 5 * τ * aLJ * ((t + 1 : ℕ) * ((t + 1 : ℕ) + 1)) := by
        set g' := y (μ 0) - y j with hg'
        have a1 := h.approx hτ k
        rw [← hg'] at a1
        have a2 : ‖rp k (g' - g)‖ ≤ 18 / 5 * τ * aLJ * t := by rw [norm_rp]; exact e4
        have e : y (μ k) - y i - lat g p = (y j - y i - lat g p0) +
            (y (μ k) - y j - rp k g') + rp k (g' - g) := by
          have : lat g p = lat g p0 + rp k g := by rw [← lat_eu, hk, lat_sub]; abel
          rw [this, rp_sub (k : ℕ) g' g]; abel
        rw [e]
        refine norm_add₃_le.trans ?_
        have a3 : (if ((k : Fin 6) : ℕ) ≤ 3 then (((k : Fin 6) : ℕ) : ℝ)
            else 6 - (((k : Fin 6) : ℕ) : ℝ)) ≤ 3 := by
          fin_cases k <;> norm_num
        have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 6 / 5 * τ * aLJ by positivity)
        push_cast
        nlinarith
      have hex1 : Hexagonal τ y (μ k) := by
        obtain ⟨c, hc, hcd⟩ := hnear (t + 1) r' ht hr'
        refine hex _ ⟨c, hc, ?_⟩
        have e : y (μ k) - c = (y i + lat g p - c) + (y (μ k) - y i - lat g p) := by abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add hcd (hdist.trans ?_))
        have h1 : ((t + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast ht
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      obtain ⟨μ', h', he⟩ := h.align hτ k hex1
      refine ⟨r', hr', μ k, μ', h', hdist, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub (y (μ' 0) - y (μ k)) (y (μ 0) - y j) g
      push_cast
      linarith
  obtain ⟨r, hr, j, μ, -, e3, -⟩ := key d le_rfl
  refine ⟨j, ?_⟩
  have hrJ : (r : ℤ) = J := by
    have h1 : (r : ℤ) * d - d * J = d * (r - J) := by ring
    rw [h1, abs_mul, abs_of_pos (by exact_mod_cast hd0 : (0 : ℤ) < d)] at hr
    have h2 : |(r : ℤ) - J| < 1 := by
      by_contra h3
      push Not at h3
      have hd0' : (0 : ℤ) < d := by exact_mod_cast hd0
      nlinarith
    have := Int.abs_lt_one_iff.mp h2
    omega
  have hvv : ((s1 * ((d : ℤ) - r), s2 * r) : ℤ × ℤ) = v := by
    refine Prod.ext ?_ ?_
    · dsimp only; rw [e1, hrJ]; congr 1; omega
    · dsimp only; rw [e2, hrJ]
  rwa [hvv] at e3

/-! ### Application to squares -/

/-- Conversion to the definition of [P]. -/
lemma HexS.toHexAt {ℓ θ : ℝ} (hℓ : 0 < ℓ) {X : Finset Plane} {p : X} (h : HexS ℓ θ (X : Set Plane) p) :
    Hexagonal θ (fun z : X => (aLJ / ℓ) • (z : Plane)) p := by
  have ha := aLJ_pos
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  have hc0 : 0 < aLJ / ℓ := by positivity
  have hca : aLJ / ℓ * ℓ = aLJ := by field_simp
  have hn : ∀ u v : Plane, ‖(aLJ / ℓ) • u - (aLJ / ℓ) • v‖ = aLJ / ℓ * ‖u - v‖ := fun u v => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le]
  have hq : ∀ u v : Plane, |‖u - v‖ ^ 2 - ℓ ^ 2| ≤ θ * ℓ ^ 2 →
      |‖(aLJ / ℓ) • u - (aLJ / ℓ) • v‖ ^ 2 - aLJ ^ 2| ≤ θ * aLJ ^ 2 := fun u v h => by
    rw [hn]
    have e : (aLJ / ℓ * ‖u - v‖) ^ 2 - aLJ ^ 2 = (aLJ / ℓ) ^ 2 * (‖u - v‖ ^ 2 - ℓ ^ 2) := by
      rw [mul_sub, ← mul_pow, ← mul_pow, hca]
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc (aLJ / ℓ) ^ 2 * |‖u - v‖ ^ 2 - ℓ ^ 2| ≤ (aLJ / ℓ) ^ 2 * (θ * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = θ * (aLJ / ℓ * ℓ) ^ 2 := by ring
      _ = _ := by rw [hca]
  refine ⟨fun k => ⟨ν k, (h1 k).1⟩, fun k e => (h1 k).2 (congrArg Subtype.val e), fun j hj hd => ?_,
    fun k => hq _ _ (h3 k), fun k => hq _ _ (h4 k), fun k => ?_⟩
  · rw [hn] at hd
    have hd' : aLJ / ℓ * ‖(j : Plane) - p‖ ≤ aLJ / ℓ * (13 / 10 * ℓ) :=
      hd.trans (le_of_eq (by field_simp))
    obtain ⟨k, hk⟩ := h2 j.1 j.2 (fun e => hj (Subtype.ext e)) (le_of_mul_le_mul_left hd' hc0)
    exact ⟨k, Subtype.ext hk⟩
  · rw [← smul_sub, ← smul_sub, cross_smul]
    exact mul_pos (by positivity) (h5 k)

lemma convex_Sqi (q : Plane) (M r : ℝ) : Convex ℝ (Sqi q M r) := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e : ∀ c : ℝ, s * c + t * c = c := fun c => by rw [← add_mul, hst, one_mul]
  constructor
  · have := add_le_add (mul_le_mul_of_nonneg_left h1.1 hs) (mul_le_mul_of_nonneg_left h2.1 ht)
    rwa [e] at this
  · have := add_le_add (mul_le_mul_of_nonneg_left h1.2 hs) (mul_le_mul_of_nonneg_left h2.2 ht)
    rwa [e] at this

lemma Sqi_near {q x y : Plane} {M r t : ℝ} (hx : x ∈ Sqi q M r) (h : ‖y - x‖ ≤ t) : y ∈ Sqi q M (r - t) := by
  intro i
  have h1 := hx i
  have h2 := (Ker.abs_coord_le (y - x) i).trans h
  rw [PiLp.sub_apply, abs_le] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma Sqi_mono {q : Plane} {M r r' : ℝ} (h : r' ≤ r) : Sqi q M r ⊆ Sqi q M r' := fun x hx i => by
  have := hx i; constructor <;> linarith [this.1, this.2]

lemma norm_sub_le_Sqi {q x y : Plane} {M r : ℝ} (hr : 0 ≤ r) (hx : x ∈ Sqi q M r) (hy : y ∈ Sqi q M r) :
    ‖x - y‖ ≤ 2 * M := by
  have h : ∀ i, |x i - y i| ≤ M := fun i => by
    have h1 := hx i; have h2 := hy i
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 := h 0; have h1 := h 1
  have hM : 0 ≤ M := (abs_nonneg _).trans h0
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_two, PiLp.sub_apply, PiLp.sub_apply, ← sq_abs, ← sq_abs (x 1 - y 1)]
  nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

/-- Frames are rotated lattices. -/
lemma lat_isometry {ℓ : ℝ} {g : Plane} (hℓ : 0 < ℓ) (hg : ‖g‖ = ℓ) :
    ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∀ v, lat g v = Q (triPoint ℓ v) := by
  obtain ⟨Q, hQ⟩ := LJ.Local.exists_frame (g := g) (by rw [hg]; exact hℓ)
  have ha := aLJ_pos
  refine ⟨Q, fun v => ?_⟩
  rw [hQ, hg, ← map_smul]
  congr 1
  change (ℓ / aLJ) • triPoint aLJ v = _
  rw [← triPoint_scale]
  congr 1; field_simp

/-- Lattice sites near a given point, for a frame. -/
lemma exists_near_lat {ℓ : ℝ} {g : Plane} (hℓ : 0 < ℓ) (hg : ‖g‖ = ℓ) (z : Plane) :
    ∃ v : ℤ × ℤ, ‖z - lat g v‖ ≤ 2 / 3 * ℓ := by
  obtain ⟨Q, hQ⟩ := lat_isometry hℓ hg
  obtain ⟨v, hv⟩ := exists_near hℓ (Q.symm z)
  refine ⟨v, ?_⟩
  rw [hQ, ← Q.symm.norm_map, map_sub, Q.symm_apply_apply]
  exact hv

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

omit S in
/-- The quadratic lower bound for the pair terms improves the constant in the definition of
hexagonality. -/
lemma upgrade {w : Plane → ℝ} {c E τ : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hτE : E ≤ c * τ ^ 2) {X : Finset Plane}
    (hquad : ∀ x : Plane, |‖x‖ ^ 2 / ℓ ^ 2 - 1| ≤ 1 / 50 → c * (‖x‖ ^ 2 / ℓ ^ 2 - 1) ^ 2 ≤ w x)
    (hE : ∀ p ∈ X.offDiag, w (p.1 - p.2) ≤ E) {p : Plane} (hp : p ∈ X)
    (h : HexS ℓ (1 / 50) (X : Set Plane) p) : HexS ℓ τ (X : Set Plane) p := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have key : ∀ u ∈ X, ∀ v ∈ X, |‖u - v‖ ^ 2 - ℓ ^ 2| ≤ 1 / 50 * ℓ ^ 2 →
      |‖u - v‖ ^ 2 - ℓ ^ 2| ≤ τ * ℓ ^ 2 := fun u hu v hv h => by
    have hne : u ≠ v := by
      rintro rfl
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_pos hℓ2] at h
      linarith
    have e : |‖u - v‖ ^ 2 / ℓ ^ 2 - 1| = |‖u - v‖ ^ 2 - ℓ ^ 2| / ℓ ^ 2 := by
      rw [← abs_of_pos hℓ2, ← abs_div, abs_of_pos hℓ2]; congr 1; field_simp
    have h6 := hquad (u - v) (by rw [e, div_le_iff₀ hℓ2]; exact h)
    have h7 := hE (u, v) (Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩)
    have h8 : (‖u - v‖ ^ 2 / ℓ ^ 2 - 1) ^ 2 ≤ τ ^ 2 := le_of_mul_le_mul_left (h6.trans (h7.trans hτE)) hc
    have h9 := abs_le_of_sq_le_sq h8 hτ
    rwa [e, div_le_iff₀ hℓ2] at h9
  exact ⟨ν, h1, h2, fun k => key _ (h1 k).1 _ hp (h3 k), fun k => key _ (h1 (k + 1)).1 _ (h1 k).1 (h4 k), h5⟩

omit S in
/-- The structure of configurations of low energy: the geometric part. -/
lemma struct_core {b ω τ : ℝ} (hℓ : 0 < ℓ) (hb1 : 1 ≤ b) (hb2 : 2 * ℓ ≤ b) (hτ0 : 0 ≤ τ) (hτ50 : τ ≤ 1 / 50)
    (hωK : (58 / ℓ + 4) * τ * b ^ 4 ≤ ω) (hωl : ω ≤ ℓ / 100) {q : Plane} {X : Finset Plane}
    (hsep : ∀ p ∈ X, ∀ p' ∈ X, p ≠ p' → 9 / 10 * ℓ < ‖p - p'‖)
    (hhex : ∀ p ∈ X, p ∈ Sqi q (b ^ 2) (2 * b) → HexS ℓ τ (X : Set Plane) p) {x₀ : Plane} (hx₀ : x₀ ∈ X)
    (hx₀i : x₀ ∈ Sqi q (b ^ 2) (6 * b)) : ∃ g : Plane, ‖g‖ = ℓ ∧
      (∀ v : ℤ × ℤ, x₀ + lat g v ∈ Sqi q (b ^ 2) (4 * b) → ∃ p ∈ X, ‖p - (x₀ + lat g v)‖ ≤ ω) ∧
      ∀ p ∈ X, p ∈ Sqi q (b ^ 2) (5 * b) → ∃ v : ℤ × ℤ, ‖p - (x₀ + lat g v)‖ ≤ ω := by
  classical
  have ha := aLJ_pos
  have hb0 : 0 < b := by linarith
  set σ := aLJ / ℓ with hσ
  have hσ0 : 0 < σ := by positivity
  have hσℓ : aLJ = σ * ℓ := by rw [hσ]; field_simp
  set y : X → Plane := fun z => σ • (z : Plane) with hy
  obtain ⟨ν, h0⟩ : Hexagonal τ y ⟨x₀, hx₀⟩ :=
    HexS.toHexAt (p := ⟨x₀, hx₀⟩) hℓ (hhex x₀ hx₀ (Sqi_mono (by linarith) hx₀i))
  set g' : Plane := (ν 0 : Plane) - x₀ with hg'
  have eg : y (ν 0) - y ⟨x₀, hx₀⟩ = σ • g' := by rw [hg', smul_sub]
  have hg'1 : |‖g'‖ - ℓ| ≤ τ * ℓ := by
    have h1 := h0.len 0
    rw [eg, norm_smul, Real.norm_of_nonneg hσ0.le, hσℓ, mul_pow, mul_pow, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)] at h1
    have h2 : |‖g'‖ ^ 2 - ℓ ^ 2| ≤ τ * ℓ ^ 2 := by
      refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (show 0 < σ ^ 2 by positivity); ring
    have h3 : ‖g'‖ ^ 2 - ℓ ^ 2 = (‖g'‖ - ℓ) * (‖g'‖ + ℓ) := by ring
    rw [h3, abs_mul, abs_of_pos (show 0 < ‖g'‖ + ℓ by positivity)] at h2
    have h4 := abs_nonneg (‖g'‖ - ℓ)
    have h5 : |‖g'‖ - ℓ| * ℓ ≤ τ * ℓ * ℓ := by nlinarith [norm_nonneg g']
    exact le_of_mul_le_mul_right h5 hℓ
  have hg'0 : 0 < ‖g'‖ := by
    have := (abs_le.mp hg'1).1
    nlinarith
  set g : Plane := (ℓ / ‖g'‖) • g' with hg
  have hgn : ‖g‖ = ℓ := by rw [hg, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hgg : ‖g' - g‖ ≤ τ * ℓ := by
    have : g' - g = (1 - ℓ / ‖g'‖) • g' := by rw [hg, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) hg'1
    rw [← abs_of_pos hg'0, ← abs_mul, abs_of_pos hg'0]; congr 1; field_simp
  have key : ∀ v : ℤ × ℤ, x₀ + lat g v ∈ Sqi q (b ^ 2) (4 * b) →
      ∃ p ∈ X, ‖p - (x₀ + lat g v)‖ ≤ ω := by
    intro v hv
    set d : ℕ := v.1.natAbs + v.2.natAbs with hd
    have hdr : (d : ℝ) = |(v.1 : ℝ)| + |(v.2 : ℝ)| := by
      rw [hd]; push_cast; simp [Nat.cast_natAbs]
    have hdb : (d : ℝ) * ℓ ≤ 4 * b ^ 2 := by
      have h1 := le_norm_lat g v
      rw [hgn, ← hdr] at h1
      have h2 := norm_sub_le_Sqi (by positivity) hv (Sqi_mono (by linarith) hx₀i)
      rw [add_sub_cancel_left] at h2
      linarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hdd : (d : ℝ) * (d + 1) ≤ 2 * (d * d) := by
      have : (d : ℝ) ≤ d * d := by exact_mod_cast Nat.le_mul_self d
      linarith
    have hbb : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
    have hlat : ‖lat g' v - lat g v‖ ≤ 4 * τ * b ^ 4 := by
      rw [← lat_sub_left]
      refine (norm_lat_le _ _).trans ?_
      rw [← hdr]
      calc (d : ℝ) * ‖g' - g‖ ≤ d * (τ * ℓ) := mul_le_mul_of_nonneg_left hgg hd0
        _ = τ * (d * ℓ) := by ring
        _ ≤ τ * (4 * b ^ 4) := mul_le_mul_of_nonneg_left
            (hdb.trans (mul_le_mul_of_nonneg_left hbb (by norm_num))) hτ0
        _ = _ := by ring
    have herr : 9 / 5 * τ * ℓ * (d * (d + 1)) ≤ 58 / ℓ * τ * b ^ 4 := by
      have h1 : ((d : ℝ) * ℓ) * (d * ℓ) ≤ (4 * b ^ 2) * (4 * b ^ 2) :=
        mul_le_mul hdb hdb (by positivity) (by positivity)
      have h2 : ℓ * ((d : ℝ) * d) ≤ 16 * b ^ 4 / ℓ := by
        rw [le_div_iff₀ hℓ]
        calc ℓ * ((d : ℝ) * d) * ℓ = ((d : ℝ) * ℓ) * (d * ℓ) := by ring
          _ ≤ _ := h1
          _ = _ := by ring
      calc 9 / 5 * τ * ℓ * (d * (d + 1)) ≤ 9 / 5 * τ * ℓ * (2 * (d * d)) :=
            mul_le_mul_of_nonneg_left hdd (by positivity)
        _ = 18 / 5 * τ * (ℓ * (d * d)) := by ring
        _ ≤ 18 / 5 * τ * (16 * b ^ 4 / ℓ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (288 / 5) / ℓ * τ * b ^ 4 := by ring
        _ ≤ _ := by
            have h3 : (288 / 5 : ℝ) / ℓ ≤ 58 / ℓ := div_le_div_of_nonneg_right (by norm_num) hℓ.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hτ0) (by positivity)
    have hsum : 58 / ℓ * τ * b ^ 4 + 4 * τ * b ^ 4 ≤ ω := by
      refine le_trans (le_of_eq ?_) hωK; ring
    have hp1 : 0 ≤ 58 / ℓ * τ * b ^ 4 := by positivity
    have hp2 : 0 ≤ 4 * τ * b ^ 4 := by positivity
    set C : Set Plane := (fun z : Plane => σ⁻¹ • z) ⁻¹' Sqi q (b ^ 2) (3 * b) with hC
    have hCc : Convex ℝ C :=
      (convex_Sqi q (b ^ 2) (3 * b)).is_linear_preimage (IsLinearMap.isLinearMap_smul (σ⁻¹))
    have hmemC : ∀ z : Plane, σ • z ∈ C ↔ z ∈ Sqi q (b ^ 2) (3 * b) := fun z => by
      rw [hC, Set.mem_preimage, inv_smul_smul₀ hσ0.ne']
    have hlb : ω ≤ b := by linarith
    obtain ⟨j, hj⟩ := chain hτ50 h0 hCc ((hmemC x₀).mpr (Sqi_mono (by linarith) hx₀i)) v (by
      rw [eg, lat_smul, ← smul_add]
      change σ • (x₀ + lat g' v) ∈ C
      rw [hmemC]
      have := Sqi_near (y := x₀ + lat g' v) (t := b) hv (by
        rw [add_sub_add_left_eq_sub]; linarith)
      rwa [show 4 * b - b = 3 * b by ring] at this) d hd (fun j ⟨c', hc', hjc⟩ => by
        refine HexS.toHexAt hℓ (hhex j.1 j.2 ?_)
        have h1 : σ⁻¹ • c' ∈ Sqi q (b ^ 2) (3 * b) := hc'
        have h2 : ‖(j : Plane) - σ⁻¹ • c'‖ ≤ b := by
          have e : y j - c' = σ • ((j : Plane) - σ⁻¹ • c') := by rw [smul_sub, smul_inv_smul₀ hσ0.ne']
          rw [e, norm_smul, Real.norm_of_nonneg hσ0.le, hσℓ] at hjc
          have h3 : ‖(j : Plane) - σ⁻¹ • c'‖ ≤ 101 / 100 * ℓ + 9 / 5 * τ * ℓ * (d * (d + 1)) := by
            refine le_of_mul_le_mul_left (hjc.trans (le_of_eq ?_)) hσ0; ring
          linarith
        have := Sqi_near h1 h2
        rwa [show 3 * b - b = 2 * b by ring] at this)
    refine ⟨j, j.2, ?_⟩
    rw [eg, lat_smul] at hj
    have e : y j - y ⟨x₀, hx₀⟩ - σ • lat g' v = σ • ((j : Plane) - x₀ - lat g' v) := by
      rw [hy]; simp only [smul_sub]
    rw [e, norm_smul, Real.norm_of_nonneg hσ0.le, hσℓ] at hj
    have h3 : ‖(j : Plane) - x₀ - lat g' v‖ ≤ 9 / 5 * τ * ℓ * (d * (d + 1)) := by
      refine le_of_mul_le_mul_left (hj.trans (le_of_eq ?_)) hσ0; ring
    have e2 : (j : Plane) - (x₀ + lat g v) = ((j : Plane) - x₀ - lat g' v) + (lat g' v - lat g v) := by abel
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨g, hgn, key, fun p hp hpi => ?_⟩
  obtain ⟨v, hv⟩ := exists_near_lat hℓ hgn (p - x₀)
  have e1 : p - (x₀ + lat g v) = p - x₀ - lat g v := by abel
  obtain ⟨p', hp', hd⟩ := key v (by
    have := Sqi_near (y := x₀ + lat g v) (t := b) hpi (by rw [norm_sub_rev, e1]; linarith)
    rwa [show 5 * b - b = 4 * b by ring] at this)
  have : p = p' := by
    by_contra hne
    have h1 := hsep p hp p' hp' hne
    have h2 := norm_sub_le_norm_sub_add_norm_sub p (x₀ + lat g v) p'
    rw [e1, norm_sub_rev (x₀ + lat g v)] at h2
    linarith
  exact ⟨v, by rw [this]; exact hd⟩

/-- The structure of configurations of low energy. -/
theorem struct_low (hℓ : 0 < ℓ) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b → ∀ (q : Plane) (X : Finset Plane),
    nh ℓ q (b ^ 2) (2 * b) X = 0 →
    (∀ p ∈ X.offDiag, S.w (p.1 - p.2) ≤ (b ^ 55)⁻¹) →
    (∀ p ∈ X, ∀ p' ∈ X, p ≠ p' → 9 / 10 * ℓ < ‖p - p'‖) ∧
    ∀ x₀ ∈ X, x₀ ∈ Sqi q (b ^ 2) (6 * b) → ∃ g : Plane, ‖g‖ = ℓ ∧
      (∀ v : ℤ × ℤ, x₀ + lat g v ∈ Sqi q (b ^ 2) (4 * b) → ∃ p ∈ X, ‖p - (x₀ + lat g v)‖ ≤ (b ^ 23)⁻¹) ∧
      ∀ p ∈ X, p ∈ Sqi q (b ^ 2) (5 * b) → ∃ v : ℤ × ℤ, ‖p - (x₀ + lat g v)‖ ≤ (b ^ 23)⁻¹ := by
  classical
  obtain ⟨w₀, hw₀, hlow⟩ := S.low
  obtain ⟨c, hc, hquad⟩ := S.quad
  have ha := aLJ_pos
  set K : ℝ := 58 / ℓ + 4 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 + 2 / w₀ + 2500 / c + K ^ 2 / c + 100 / ℓ + 2 * ℓ, by
    have : 0 ≤ 2 / w₀ + 2500 / c + K ^ 2 / c + 100 / ℓ + 2 * ℓ := by positivity
    linarith, fun b hb q X hnh hE => ?_⟩
  have g1 : 0 < 2 / w₀ := by positivity
  have g2 : 0 < 2500 / c := by positivity
  have g3 : 0 < K ^ 2 / c := by positivity
  have g4 : 0 < 100 / ℓ := by positivity
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hbw : 2 / w₀ ≤ b := by linarith
  have hbc : 2500 / c ≤ b := by linarith
  have hbK : K ^ 2 / c ≤ b := by linarith
  have hbl : 100 / ℓ ≤ b := by linarith
  have hb2 : 2 * ℓ ≤ b := by linarith
  have hb55 : b ≤ b ^ 55 := le_self_pow₀ hb1 (by norm_num)
  have hEw : (b ^ 55)⁻¹ < w₀ := by
    rw [inv_lt_comm₀ (by positivity) hw₀]
    have h1 : w₀⁻¹ < 2 / w₀ := by rw [inv_eq_one_div]; exact div_lt_div_of_pos_right (by norm_num) hw₀
    linarith
  set τ := Real.sqrt ((b ^ 55)⁻¹ / c) with hτd
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ2 : τ ^ 2 = (b ^ 55)⁻¹ / c := Real.sq_sqrt (by positivity)
  have hτE : (b ^ 55)⁻¹ ≤ c * τ ^ 2 := by rw [hτ2]; field_simp; exact le_rfl
  have hτ50 : τ ≤ 1 / 50 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hτ2, ← one_div, div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hc] at hbc
    nlinarith
  set ω := (b ^ 23)⁻¹ with hω
  have hω0 : 0 < ω := by positivity
  have hωK : K * τ * b ^ 4 ≤ ω := by
    refine le_of_sq_le_sq ?_ hω0.le
    rw [mul_pow, mul_pow, hτ2, hω, inv_pow, ← pow_mul, ← pow_mul]
    rw [div_le_iff₀ hc] at hbK
    have e : K ^ 2 * ((b ^ 55)⁻¹ / c) * b ^ (4 * 2) = K ^ 2 / (c * b ^ 47) := by
      rw [show b ^ 55 = b ^ 47 * b ^ 8 by rw [← pow_add]]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : (b ^ (23 * 2))⁻¹ * (c * b ^ 47) = b * c := by
      rw [show b ^ 47 = b ^ (23 * 2) * b by rw [← pow_succ]]; field_simp
    rw [e2]; exact hbK
  have hωl : ω ≤ ℓ / 100 := by
    have h1 : b ≤ b ^ 23 := le_self_pow₀ hb1 (by norm_num)
    rw [hω, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    linarith
  have hsep : ∀ p ∈ X, ∀ p' ∈ X, p ≠ p' → 9 / 10 * ℓ < ‖p - p'‖ := fun p hp p' hp' hne => by
    by_contra h
    push Not at h
    have h1 := hlow (p - p') (sub_ne_zero.mpr hne) h
    have h2 : Gen.V m n ‖p - p'‖ - S.K.F (p - p') ≤ (b ^ 55)⁻¹ :=
      hE (p, p') (Finset.mem_offDiag.mpr ⟨hp, hp', hne⟩)
    linarith
  refine ⟨hsep, fun x₀ hx₀ hx₀i => ?_⟩
  have hhex : ∀ p ∈ X, p ∈ Sqi q (b ^ 2) (2 * b) → HexS ℓ τ (X : Set Plane) p := fun p hp hpi => by
    refine upgrade (w := S.w) hℓ hc hτ0 hτE hquad hE hp ?_
    by_contra h
    unfold nh at hnh
    rw [Finset.card_eq_zero] at hnh
    have : p ∈ (∅ : Finset Plane) := by rw [← hnh]; exact Finset.mem_filter.mpr ⟨hp, hpi, h⟩
    exact absurd this (Finset.notMem_empty _)
  exact struct_core hℓ hb1 hb2 hτ0 hτ50 hωK hωl hsep hhex hx₀ hx₀i

end SPair

end LJ.Low