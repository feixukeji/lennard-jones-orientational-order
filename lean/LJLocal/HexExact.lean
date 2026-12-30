import LJLocal.Hex
import LJLocal.PackingExact
import LJLocal.Statement

/-!
# `τ`-hexagonal points, propagation with explicit constants

`HexAt τ y i ν` is the definition of Section 7.1: the six points within `1.3 a` of `y i`, numbered
counterclockwise by `ν`, with squared lengths and squared consecutive distances in `a²(1 ± τ)`.
-/

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

/-! ### Rotation by `π/3` -/

/-- Rotation by `π/3`. -/
noncomputable def rot6 : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun v => !₂[v 0 / 2 - Real.sqrt 3 / 2 * v 1, Real.sqrt 3 / 2 * v 0 + v 1 / 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun v => by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
        rw [norm_sq_coord, norm_sq_coord]
        simp
        linear_combination (v 0 ^ 2 / 4 + v 1 ^ 2 / 4) * h3 } rfl

lemma rot6_apply0 (v : Plane) : rot6 v 0 = v 0 / 2 - Real.sqrt 3 / 2 * v 1 := by
  change (!₂[v 0 / 2 - Real.sqrt 3 / 2 * v 1, Real.sqrt 3 / 2 * v 0 + v 1 / 2] : Plane) 0 = _
  simp

lemma rot6_apply1 (v : Plane) : rot6 v 1 = Real.sqrt 3 / 2 * v 0 + v 1 / 2 := by
  change (!₂[v 0 / 2 - Real.sqrt 3 / 2 * v 1, Real.sqrt 3 / 2 * v 0 + v 1 / 2] : Plane) 1 = _
  simp

lemma rot6_rot6 (v : Plane) : rot6 (rot6 v) = rot6 v - v := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · change rot6 (rot6 v) 0 = rot6 v 0 - v 0
    simp only [rot6_apply0, rot6_apply1]
    linear_combination (-(v 0) / 4) * h3
  · change rot6 (rot6 v) 1 = rot6 v 1 - v 1
    simp only [rot6_apply0, rot6_apply1]
    linear_combination (-(v 1) / 4) * h3

lemma rot6_pow3 (v : Plane) : rot6 (rot6 (rot6 v)) = -v := by
  rw [rot6_rot6 v, map_sub, rot6_rot6 v]; abel

/-- `cross u v = u₀ v₁ - u₁ v₀`. -/
def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

lemma cross_sq (u v : Plane) : cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  rw [cross, inner_coord, norm_sq_coord, norm_sq_coord]; ring

lemma inner_rot6 (u v : Plane) :
    inner ℝ v (rot6 u) = inner ℝ u v / 2 + Real.sqrt 3 / 2 * cross u v := by
  rw [inner_coord, inner_coord, rot6_apply0, rot6_apply1, cross]; ring

lemma cube_bound {x y z t : ℝ} (hx : |x| ≤ t) (hy : |y| ≤ t) (hz : |z| ≤ t) :
    (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ≤ 8 * t ^ 2 := by
  have m : ∀ x y z : ℝ, -t ≤ x → x ≤ y → y ≤ z → z ≤ t →
      (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ≤ 8 * t ^ 2 := by
    intro x y z h1 h2 h3 h4
    have a1 : (z - x) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a2 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    have a3 : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 =
        2 * (z - x) ^ 2 - 2 * ((y - x) * (z - y)) := by ring
    rw [a3]; linarith
  obtain ⟨u1, u2⟩ := abs_le.mp hx
  obtain ⟨v1, v2⟩ := abs_le.mp hy
  obtain ⟨w1, w2⟩ := abs_le.mp hz
  rcases le_total x y with p | p <;> rcases le_total y z with q | q
  · exact m x y z u1 p q w2
  · rcases le_total x z with r | r
    · have := m x z y u1 r q v2; linarith
    · have := m z x y w1 r p v2; linarith
  · rcases le_total x z with r | r
    · have := m y x z v1 p r w2; linarith
    · have := m y z x v1 q r u2; linarith
  · have := m z y x w1 q p u2; linarith

lemma root_bound {T t S D : ℝ} (hT0 : 0 < T) (ht0 : 0 ≤ t) (htT : t ≤ T / 50)
    (hS1 : 147 / 100 * T ≤ S) (hD : D ≤ 8 * t ^ 2) :
    (S - 36 / 25 * (t ^ 2 / T)) ^ 2 ≤ S ^ 2 - D / 2 := by
  set q := t ^ 2 / T with hq
  have hqT : q * T = t ^ 2 := by rw [hq]; field_simp
  have hq0 : 0 ≤ q := by positivity
  have hqs : q ≤ T / 2500 := by
    rw [hq, div_le_iff₀ hT0]
    have := pow_le_pow_left₀ ht0 htT 2
    calc t ^ 2 ≤ (T / 50) ^ 2 := this
      _ = T / 2500 * T := by ring
  have h5 : q * (147 / 100 * T) ≤ q * S := mul_le_mul_of_nonneg_left hS1 hq0
  have h6 : q * q ≤ q * (T / 2500) := mul_le_mul_of_nonneg_left hqs hq0
  have h7 : 0 ≤ q * T := mul_nonneg hq0 hT0.le
  have e : (S - 36 / 25 * q) ^ 2 = S ^ 2 - 72 / 25 * (q * S) + 1296 / 625 * (q * q) := by ring
  rw [e]
  linarith

/-- One step around a hexagon. -/
lemma hex_step {u v : Plane} {A τ : ℝ} (hA : 0 < A) (h0 : 0 ≤ τ) (hτ : τ ≤ 1 / 50)
    (hu : |‖u‖ ^ 2 - A ^ 2| ≤ τ * A ^ 2) (hv : |‖v‖ ^ 2 - A ^ 2| ≤ τ * A ^ 2)
    (huv : |‖v - u‖ ^ 2 - A ^ 2| ≤ τ * A ^ 2) (hc : 0 < cross u v) :
    ‖v - rot6 u‖ ≤ 6 / 5 * τ * A := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := by positivity
  set a := ‖v‖ ^ 2 with ha
  set b := ‖u‖ ^ 2 with hb
  set c := ‖v - u‖ ^ 2 with hc'
  set X := cross u v with hX
  set T := A ^ 2 with hT
  have hT0 : 0 < T := by positivity
  have hin : inner ℝ u v = (a + b - c) / 2 := by
    have := norm_sub_sq_real v u
    rw [real_inner_comm] at this
    linarith
  have hX2 : X ^ 2 = a * b - ((a + b - c) / 2) ^ 2 := by rw [hX, cross_sq, hin]; ring
  set S := (a + b + c) / 2 with hS
  have hE : ‖v - rot6 u‖ ^ 2 = S - Real.sqrt 3 * X := by
    rw [norm_sub_sq_real, rot6.norm_map, inner_rot6, hin]; ring
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  obtain ⟨v1, v2⟩ := abs_le.mp hv
  obtain ⟨w1, w2⟩ := abs_le.mp huv
  set t := τ * T with ht
  have ht0 : 0 ≤ t := by positivity
  have htT : t ≤ T / 50 := by rw [ht]; nlinarith
  have hS1 : 147 / 100 * T ≤ S := by rw [hS]; linarith
  -- `3X² = S² - ½((a-b)²+(b-c)²+(c-a)²)`
  have key : (Real.sqrt 3 * X) ^ 2 =
      S ^ 2 - ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by
    rw [mul_pow, h3, hX2, hS]; ring
  have hcube : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 8 * t ^ 2 := by
    have := cube_bound (x := a - T) (y := b - T) (z := c - T) hv hu huv
    calc _ = (a - T - (b - T)) ^ 2 + (b - T - (c - T)) ^ 2 + (c - T - (a - T)) ^ 2 := by ring
      _ ≤ _ := this
  -- `S - (36/25) t²/T ≤ √3 X`
  have hlow : S - 36 / 25 * (t ^ 2 / T) ≤ Real.sqrt 3 * X := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [key]
    exact root_bound hT0 ht0 htT hS1 hcube
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hE]
  have e : (6 / 5 * τ * A) ^ 2 = 36 / 25 * (t ^ 2 / T) := by
    rw [ht, hT]; field_simp; ring
  rw [e]
  linarith

/-! ### Hexagonal points -/

structure HexAt {κ : Type*} (τ : ℝ) (y : κ → Plane) (i : κ) (ν : Fin 6 → κ) : Prop where
  ne : ∀ k, ν k ≠ i
  cover : ∀ j, j ≠ i → ‖y j - y i‖ ≤ 13 / 10 * aLJ → ∃ k, ν k = j
  len : ∀ k, |‖y (ν k) - y i‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2
  side : ∀ k, |‖y (ν (k + 1)) - y (ν k)‖ ^ 2 - aLJ ^ 2| ≤ τ * aLJ ^ 2
  ccw : ∀ k, 0 < cross (y (ν k) - y i) (y (ν (k + 1)) - y i)

/-- `τ`-hexagonal points. -/
def Hexagonal {κ : Type*} (τ : ℝ) (y : κ → Plane) (i : κ) : Prop := ∃ ν, HexAt τ y i ν

/-- `rot6 ^ k`. -/
noncomputable def rp : ℕ → Plane → Plane
  | 0, v => v
  | n + 1, v => rot6 (rp n v)

lemma rp_sub (n : ℕ) (u v : Plane) : rp n (u - v) = rp n u - rp n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rp, ih, map_sub]; rfl

lemma norm_rp (n : ℕ) (v : Plane) : ‖rp n v‖ = ‖v‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rp, rot6.norm_map, ih]

lemma rp_add_three (n : ℕ) (v : Plane) : rp (n + 3) v = -rp n v := rot6_pow3 _

namespace HexAt

variable {κ : Type*} {τ : ℝ} {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}

lemma tau_nonneg (h : HexAt τ y i ν) : 0 ≤ τ :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.len 0)) (pow_pos aLJ_pos 2)

lemma step (h : HexAt τ y i ν) (hτ : τ ≤ 1 / 50) (k : Fin 6) :
    ‖(y (ν (k + 1)) - y i) - rot6 (y (ν k) - y i)‖ ≤ 6 / 5 * τ * aLJ := by
  refine hex_step aLJ_pos h.tau_nonneg hτ (h.len k) (h.len (k + 1)) ?_ (h.ccw k)
  rw [sub_sub_sub_cancel_right]
  exact h.side k

lemma shift (h : HexAt τ y i ν) (c : Fin 6) : HexAt τ y i (fun k => ν (k + c)) where
  ne k := h.ne _
  cover j hj hd := by
    obtain ⟨k, hk⟩ := h.cover j hj hd
    exact ⟨k - c, by rw [sub_add_cancel, hk]⟩
  len k := h.len _
  side k := by
    have := h.side (k + c)
    rwa [add_right_comm] at this
  ccw k := by
    have := h.ccw (k + c)
    rwa [add_right_comm] at this

lemma norm_le (h : HexAt τ y i ν) (hτ : τ ≤ 1 / 50) (k : Fin 6) :
    ‖y (ν k) - y i‖ ≤ 101 / 100 * aLJ := by
  have ha := aLJ_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := (abs_le.mp (h.len k)).2
  have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg aLJ)
  rw [mul_pow]
  linarith [sq_nonneg aLJ]

lemma le_dist (h : HexAt τ y i ν) (hτ : τ ≤ 1 / 50) {j : κ} (hj : j ≠ i) :
    49 / 50 * aLJ ^ 2 ≤ ‖y j - y i‖ ^ 2 := by
  have ha := aLJ_pos
  by_cases hc : ‖y j - y i‖ ≤ 13 / 10 * aLJ
  · obtain ⟨k, rfl⟩ := h.cover j hj hc
    have h1 := (abs_le.mp (h.len k)).1
    have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg aLJ)
    linarith
  · have h1 := pow_le_pow_left₀ (by positivity) (not_le.mp hc).le 2
    rw [mul_pow] at h1
    have : 0 < aLJ ^ 2 := by positivity
    linarith

/-- The six directions are the rotations of the first one. -/
lemma approx (h : HexAt τ y i ν) (hτ : τ ≤ 1 / 50) (k : Fin 6) :
    ‖(y (ν k) - y i) - rp k (y (ν 0) - y i)‖ ≤
      6 / 5 * τ * aLJ * (if (k : ℕ) ≤ 3 then ((k : ℕ) : ℝ) else 6 - ((k : ℕ) : ℝ)) := by
  set e := 6 / 5 * τ * aLJ with he
  set p : Fin 6 → Plane := fun k => y (ν k) - y i with hp
  have st : ∀ k, ‖p (k + 1) - rot6 (p k)‖ ≤ e := fun k => h.step hτ k
  have s1 : ‖p 1 - rp 1 (p 0)‖ ≤ e := st 0
  have push : ∀ (a b c : Plane) (r : ℝ), ‖b - c‖ ≤ r → ‖a - rot6 b‖ ≤ e →
      ‖a - rot6 c‖ ≤ r + e := by
    intro a b c r h1 h2
    have e1 : a - rot6 c = (a - rot6 b) + rot6 (b - c) := by rw [map_sub]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [rot6.norm_map]; linarith
  have s2 : ‖p 2 - rp 2 (p 0)‖ ≤ e + e := push _ _ _ _ s1 (st 1)
  have s3 : ‖p 3 - rp 3 (p 0)‖ ≤ e + e + e := push _ _ _ _ s2 (st 2)
  -- backwards from `p 0 = p 6`
  have pull : ∀ (a b c : Plane) (r : ℝ), ‖a - rot6 c‖ ≤ r → ‖a - rot6 b‖ ≤ e →
      ‖b - c‖ ≤ r + e := by
    intro a b c r h1 h2
    rw [← rot6.norm_map, map_sub]
    have e1 : rot6 b - rot6 c = (a - rot6 c) - (a - rot6 b) := by abel
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have r6 : rp 6 (p 0) = p 0 := by
    have h1 : rp 6 (p 0) = -rp 3 (p 0) := rp_add_three 3 (p 0)
    have h2 : rp 3 (p 0) = -p 0 := rp_add_three 0 (p 0)
    rw [h1, h2, neg_neg]
  have s6 : ‖p 0 - rot6 (rp 5 (p 0))‖ ≤ 0 := by
    change ‖p 0 - rp 6 (p 0)‖ ≤ 0
    rw [r6, sub_self, norm_zero]
  have s5 : ‖p 5 - rp 5 (p 0)‖ ≤ 0 + e := pull _ _ _ _ s6 (st 5)
  have s4 : ‖p 4 - rp 4 (p 0)‖ ≤ 0 + e + e := pull _ _ _ _ s5 (st 4)
  fin_cases k
  · change ‖p 0 - p 0‖ ≤ _; simp
  · refine s1.trans (le_of_eq ?_); simp
  · refine s2.trans (le_of_eq ?_); simp; ring
  · refine s3.trans (le_of_eq ?_); simp; ring
  · refine s4.trans (le_of_eq ?_); norm_num; ring
  · refine s5.trans (le_of_eq ?_); norm_num

/-- The frames of two adjacent hexagonal points can be matched. -/
lemma align (h : HexAt τ y i ν) (hτ : τ ≤ 1 / 50) (k : Fin 6) (hex : Hexagonal τ y (ν k)) :
    ∃ μ, HexAt τ y (ν k) μ ∧
      ‖(y (μ 0) - y (ν k)) - (y (ν 0) - y i)‖ ≤ 18 / 5 * τ * aLJ := by
  obtain ⟨μ₀, h₀⟩ := hex
  have ha := aLJ_pos
  obtain ⟨m, hm⟩ := h₀.cover i (h.ne k).symm (by
    rw [norm_sub_rev]
    exact (h.norm_le hτ k).trans (mul_le_mul_of_nonneg_right (by norm_num) ha.le))
  have h₁ := h₀.shift (m - (k + 3))
  set μ : Fin 6 → κ := fun j => μ₀ (j + (m - (k + 3))) with hμ
  have hμk : μ (k + 3) = i := by simp only [hμ]; rw [add_sub_cancel, hm]
  refine ⟨μ, h₁, ?_⟩
  set g := y (ν 0) - y i with hg
  set g' := y (μ 0) - y (ν k) with hg'
  have a1 := h.approx hτ k
  have a2 := h₁.approx hτ (k + 3)
  rw [hμk, ← hg'] at a2
  rw [← hg] at a1
  have e0 : 0 ≤ τ * aLJ := mul_nonneg h.tau_nonneg ha.le
  -- opposite directions
  have opp : ∀ v, rp ((k + 3 : Fin 6) : ℕ) v = -rp k v := by
    intro v
    have r3 : ∀ n, rp (n + 3) v = -rp n v := fun n => rp_add_three n v
    fin_cases k
    · exact r3 0
    · exact r3 1
    · exact r3 2
    · change rp 0 v = -rp 3 v; rw [r3 0, neg_neg]
    · change rp 1 v = -rp 4 v; rw [r3 1, neg_neg]
    · change rp 2 v = -rp 5 v; rw [r3 2, neg_neg]
  rw [opp] at a2
  have e : rp k (g' - g) = (y i - y (ν k) - -rp k g') + (y (ν k) - y i - rp k g) := by
    rw [rp_sub]; abel
  rw [← norm_rp k, e]
  refine (norm_add_le _ _).trans ((add_le_add a2 a1).trans (le_of_eq ?_))
  fin_cases k <;> simp <;> ring

end HexAt

/-! ### Graph distance in the triangular lattice -/

def hd (p : ℤ × ℤ) : ℕ := max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)

/-- The unit vectors, counterclockwise. -/
def eu : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

lemma hd_step {p : ℤ × ℤ} {m : ℕ} (h : hd p = m + 1) : ∃ k, hd (p - eu k) ≤ m := by
  obtain ⟨a, b⟩ := p
  unfold hd at h ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at h ⊢
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
  · by_cases c : a.natAbs + b.natAbs = 0
    · omega
    · exact ⟨3, by simp only [eu, Matrix.cons_val]; omega⟩
  · exact ⟨3, by simp only [eu, Matrix.cons_val]; omega⟩
  · exact ⟨2, by simp only [eu, Matrix.cons_val]; omega⟩
  · exact ⟨4, by simp only [eu, Matrix.cons_val]; omega⟩
  · omega
  · exact ⟨1, by simp only [eu, Matrix.cons_val]; omega⟩
  · exact ⟨5, by simp only [eu, Matrix.cons_val]; omega⟩
  · exact ⟨0, by simp only [eu, Matrix.cons_val]; omega⟩
  · exact ⟨0, by simp only [eu, Matrix.cons_val]; omega⟩

/-- `p ↦ p₁ g + p₂ rot6 g`. -/
noncomputable def lat (g : Plane) (p : ℤ × ℤ) : Plane := (p.1 : ℝ) • g + (p.2 : ℝ) • rot6 g

lemma lat_sub (g : Plane) (p q : ℤ × ℤ) : lat g (p - q) = lat g p - lat g q := by
  unfold lat
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_smul]; abel

lemma lat_eu (g : Plane) (k : Fin 6) : lat g (eu k) = rp k g := by
  have r3 : ∀ n, rp (n + 3) g = -rp n g := fun n => rp_add_three n g
  fin_cases k
  · change lat g (1, 0) = g; simp [lat]
  · change lat g (0, 1) = rot6 g; simp [lat]
  · change lat g (-1, 1) = rot6 (rot6 g); rw [rot6_rot6]; simp [lat]; abel
  · change lat g (-1, 0) = rp 3 g; rw [r3 0]; simp [lat, rp]
  · change lat g (0, -1) = rp 4 g; rw [r3 1]; simp [lat, rp]
  · change lat g (1, -1) = rp 5 g; rw [r3 2]
    change _ = -rot6 (rot6 g)
    rw [rot6_rot6]; simp [lat]; abel

/-- Lemma 7.5 (propagation), before normalising the frame. -/
lemma propagate_exact {κ : Type*} {τ : ℝ} (hτ : τ ≤ 1 / 50) {y : κ → Plane} {i : κ}
    {ν : Fin 6 → κ} (h0 : HexAt τ y i ν) (n : ℕ)
    (hball : ∀ j, ‖y j - y i‖ ≤ n * (101 / 100 * aLJ) → Hexagonal τ y j) :
    ∀ m : ℕ, m ≤ n → ∀ p : ℤ × ℤ, hd p ≤ m → ∃ (j : κ) (μ : Fin 6 → κ), HexAt τ y j μ ∧
      ‖y j - y i - lat (y (ν 0) - y i) p‖ ≤ 9 / 5 * τ * aLJ * (m * (m + 1)) ∧
      ‖(y (μ 0) - y j) - (y (ν 0) - y i)‖ ≤ 18 / 5 * τ * aLJ * m ∧
      ‖y j - y i‖ ≤ m * (101 / 100 * aLJ) := by
  have ha := aLJ_pos
  have hτ0 := h0.tau_nonneg
  have hta : 0 ≤ τ * aLJ := mul_nonneg hτ0 ha.le
  set g := y (ν 0) - y i with hg
  intro m
  induction m with
  | zero =>
    intro _ p hp
    have hp0 : p = 0 := by
      unfold hd at hp
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    refine ⟨i, ν, h0, ?_, ?_, ?_⟩
    · rw [hp0]; simp [lat]
    · rw [← hg, sub_self, norm_zero]; simp
    · simp
  | succ m ih =>
    intro hmn p hp
    have hm : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hle : hd p ≤ m
    · obtain ⟨j, μ, h, e1, e2, e3⟩ := ih (by omega) p hle
      refine ⟨j, μ, h, e1.trans ?_, e2.trans ?_, e3.trans ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hm (by linarith) (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left hm (by positivity)
      · exact mul_le_mul_of_nonneg_right hm (by positivity)
    obtain ⟨k, hk⟩ := hd_step (show hd p = m + 1 by omega)
    obtain ⟨j, μ, h, e1, e2, e3⟩ := ih (by omega) (p - eu k) hk
    have hstep := h.norm_le hτ k
    have hfar : ‖y (μ k) - y i‖ ≤ (m + 1 : ℕ) * (101 / 100 * aLJ) := by
      have := norm_sub_le_norm_sub_add_norm_sub (y (μ k)) (y j) (y i)
      push_cast; linarith
    have hn : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    have hex := hball (μ k) (hfar.trans (mul_le_mul_of_nonneg_right hn (by positivity)))
    obtain ⟨μ', h', he⟩ := h.align hτ k hex
    refine ⟨μ k, μ', h', ?_, ?_, hfar⟩
    · set g' := y (μ 0) - y j with hg'
      have a1 := h.approx hτ k
      rw [← hg'] at a1
      have a2 : ‖rp k (g' - g)‖ ≤ 18 / 5 * τ * aLJ * m := by rw [norm_rp]; exact e2
      have e : y (μ k) - y i - lat g p = (y j - y i - lat g (p - eu k)) +
          (y (μ k) - y j - rp k g') + rp k (g' - g) := by
        rw [lat_sub, lat_eu, rp_sub (k : ℕ) g' g]; abel
      rw [e]
      refine norm_add₃_le.trans ?_
      have a3 : (if ((k : Fin 6) : ℕ) ≤ 3 then (((k : Fin 6) : ℕ) : ℝ)
          else 6 - (((k : Fin 6) : ℕ) : ℝ)) ≤ 3 := by
        fin_cases k <;> norm_num
      have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 6 / 5 * τ * aLJ by positivity)
      push_cast
      nlinarith
    · have := norm_sub_le_norm_sub_add_norm_sub (y (μ' 0) - y (μ k)) (y (μ 0) - y j) g
      push_cast
      linarith

/-! ### Normalising the frame -/

/-- The rotation taking `(1,0)` to the direction of `g`. -/
noncomputable def frame (g : Plane) (hg : ‖g‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun v => v 0 • g + v 1 • rotJ g
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun v => by
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
        have h1 : g 0 ^ 2 + g 1 ^ 2 = 1 := by rw [← norm_sq_coord, hg, one_pow]
        rw [norm_sq_coord, norm_sq_coord]
        change (v 0 * g 0 + v 1 * rotJ g 0) ^ 2 + (v 0 * g 1 + v 1 * rotJ g 1) ^ 2 = _
        rw [rotJ_apply0, rotJ_apply1]
        linear_combination (v 0 ^ 2 + v 1 ^ 2) * h1 } rfl

lemma frame_apply (g : Plane) (hg : ‖g‖ = 1) (v : Plane) :
    frame g hg v = v 0 • g + v 1 • rotJ g := rfl

lemma rot6_eq (g : Plane) : rot6 g = (1 / 2 : ℝ) • g + (Real.sqrt 3 / 2) • rotJ g := by
  ext i
  fin_cases i
  · change rot6 g 0 = 1 / 2 * g 0 + Real.sqrt 3 / 2 * rotJ g 0
    rw [rot6_apply0, rotJ_apply0]; ring
  · change rot6 g 1 = 1 / 2 * g 1 + Real.sqrt 3 / 2 * rotJ g 1
    rw [rot6_apply1, rotJ_apply1]; ring

/-- Lattice vectors in the frame of `g`. -/
lemma exists_frame {g : Plane} (hg : 0 < ‖g‖) :
    ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, ∀ p, lat g p = (‖g‖ / aLJ) • Q (ev p) := by
  have hu : ‖(‖g‖⁻¹) • g‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg.ne']
  refine ⟨frame _ hu, fun p => ?_⟩
  have ha := aLJ_pos.ne'
  have hg' := hg.ne'
  rw [frame_apply, ev_apply0, ev_apply1, lat, rot6_eq, map_smul]
  simp only [smul_add, smul_smul]
  have c1 : ‖g‖ / aLJ * (aLJ * ((p.1 : ℝ) + (p.2 : ℝ) / 2) * ‖g‖⁻¹) = p.1 + p.2 * (1 / 2) := by
    field_simp
  have c2 : ‖g‖ / aLJ * (aLJ * (Real.sqrt 3 / 2 * (p.2 : ℝ)) * ‖g‖⁻¹) =
      p.2 * (Real.sqrt 3 / 2) := by
    field_simp
  rw [c1, c2, add_smul]; abel

lemma norm_ev_le_hd (p : ℤ × ℤ) : ‖ev p‖ ≤ aLJ * hd p := by
  have ha := aLJ_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_ev_sq, mul_pow, hexNat_cast]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : |(p.1 : ℝ)| ≤ hd p := by
    have : p.1.natAbs ≤ hd p := le_max_left _ _
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
  have h2 : |(p.2 : ℝ)| ≤ hd p := by
    have : p.2.natAbs ≤ hd p := (le_max_left _ _).trans (le_max_right _ _)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
  have h3 : |(p.1 : ℝ) + p.2| ≤ hd p := by
    have : (p.1 + p.2).natAbs ≤ hd p := (le_max_right _ _).trans (le_max_right _ _)
    rw [← Int.cast_add, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  obtain ⟨c1, c2⟩ := abs_le.mp h3
  set r : ℝ := ((hd p : ℕ) : ℝ)
  rcases le_total 0 (p.1 : ℝ) with s | s <;> rcases le_total 0 (p.2 : ℝ) with t | t
  · nlinarith [mul_nonneg s t]
  · rcases le_total 0 ((p.1 : ℝ) + p.2) with u | u <;> nlinarith
  · rcases le_total 0 ((p.1 : ℝ) + p.2) with u | u <;> nlinarith
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos s t]

lemma hd_le_norm_ev (p : ℤ × ℤ) : Real.sqrt 3 / 2 * aLJ * hd p ≤ ‖ev p‖ := by
  have ha := aLJ_pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_ev_sq, hexNat_cast]
  have e : (Real.sqrt 3 / 2 * aLJ * (hd p : ℝ)) ^ 2 = aLJ ^ 2 * (3 / 4 * (hd p : ℝ) ^ 2) := by
    rw [mul_pow, mul_pow, div_pow, h3]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have c : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
    intro z; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hcases : hd p = p.1.natAbs ∨ hd p = p.2.natAbs ∨ hd p = (p.1 + p.2).natAbs := by
    unfold hd; omega
  rcases hcases with h | h | h
  · rw [h, c]; nlinarith [sq_nonneg ((p.1 : ℝ) + 2 * p.2)]
  · rw [h, c]; nlinarith [sq_nonneg (2 * (p.1 : ℝ) + p.2)]
  · rw [h, c]; push_cast; nlinarith [sq_nonneg ((p.1 : ℝ) - p.2)]

/-- Theorem 1.4, geometric part: if all points within `1.03 ν a` are `τ`-hexagonal, and
`11 a τ ν² ≤ ε ≤ a/4`, `2(R+a)/(√3 a) ≤ ν`, then `i` is `(R, ε)`-regular. -/
theorem good_of_hexagonal {κ : Type*} {τ R ε : ℝ} (hτ : τ ≤ 1 / 50) {y : κ → Plane} {i : κ}
    {n : ℕ} (hR : 0 ≤ R) (hn : 2 * (R + aLJ) / (Real.sqrt 3 * aLJ) ≤ n)
    (hε : 11 * aLJ * τ * (n : ℝ) ^ 2 ≤ ε) (hεa : ε ≤ aLJ / 4)
    (hball : ∀ j, ‖y j - y i‖ ≤ 103 / 100 * n * aLJ → Hexagonal τ y j) : Good R ε y i := by
  classical
  have ha := aLJ_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  obtain ⟨ν, h0⟩ := hball i (by rw [sub_self, norm_zero]; positivity)
  have hτ0 := h0.tau_nonneg
  have hna : (0 : ℝ) ≤ n * aLJ := by positivity
  have key := propagate_exact hτ h0 n (fun j hj => hball j (hj.trans (by linarith))) n le_rfl
  set g := y (ν 0) - y i with hg
  have hlen := h0.len 0
  rw [← hg] at hlen
  have hg0 : 0 < ‖g‖ := by
    rw [norm_pos_iff]
    intro h
    rw [h, norm_zero] at hlen
    have h1 := (abs_le.mp hlen).1
    have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg aLJ)
    have : 0 < aLJ ^ 2 := by positivity
    norm_num at h1
    linarith
  have hgl : 98 / 100 * aLJ ≤ ‖g‖ := by
    refine le_of_sq_le_sq ?_ hg0.le
    have h1 := (abs_le.mp hlen).1
    have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg aLJ)
    rw [mul_pow]
    linarith [sq_nonneg aLJ]
  have hgd : |‖g‖ - aLJ| ≤ 11 / 20 * τ * aLJ := by
    have e : ‖g‖ ^ 2 - aLJ ^ 2 = (‖g‖ - aLJ) * (‖g‖ + aLJ) := by ring
    rw [e, abs_mul, abs_of_pos (show 0 < ‖g‖ + aLJ by linarith)] at hlen
    have h1 : |‖g‖ - aLJ| * (198 / 100 * aLJ) ≤ τ * aLJ ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hlen
    have h2 : |‖g‖ - aLJ| * (198 / 100) ≤ τ * aLJ := by
      refine le_of_mul_le_mul_right ?_ ha
      calc _ = |‖g‖ - aLJ| * (198 / 100 * aLJ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have : 0 ≤ τ * aLJ := by positivity
    linarith
  obtain ⟨Q, hQ⟩ := exists_frame hg0
  have hdn : ∀ p : ℤ × ℤ, ‖ev p‖ ≤ R + aLJ → hd p ≤ n := by
    intro p hp
    have h1 := (hd_le_norm_ev p).trans hp
    have h2 : (hd p : ℝ) ≤ 2 * (R + aLJ) / (Real.sqrt 3 * aLJ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast h2.trans hn
  -- `n ≥ 1`
  have hn1 : (1 : ℝ) ≤ n := by
    have : hd (1, 0) ≤ n := hdn (1, 0) (by
      rw [norm_ev_unit (by decide)]; linarith)
    have h1 : hd (1, 0) = 1 := by decide
    rw [h1] at this
    exact_mod_cast this
  set π : ℤ × ℤ → κ := fun p => if h : hd p ≤ n then (key p h).choose else i with hπ
  have hπs : ∀ p : ℤ × ℤ, ‖ev p‖ ≤ R + aLJ → Hexagonal τ y (π p) ∧
      ‖y (π p) - y i - Q (ev p)‖ ≤ ε := by
    intro p hp
    have hl := hdn p hp
    simp only [hπ]
    rw [dif_pos hl]
    obtain ⟨μ, h, e1, _, _⟩ := (key p hl).choose_spec
    refine ⟨⟨μ, h⟩, ?_⟩
    set j := (key p hl).choose
    have e2 : ‖lat g p - Q (ev p)‖ ≤ 11 / 20 * τ * aLJ * n := by
      have e3 : lat g p - Q (ev p) = ((‖g‖ - aLJ) / aLJ) • Q (ev p) := by
        rw [hQ, sub_div, div_self ha.ne', sub_smul, one_smul]
      rw [e3, norm_smul, Q.norm_map, Real.norm_eq_abs, abs_div, abs_of_pos ha]
      have h4 : ‖ev p‖ ≤ aLJ * n := (norm_ev_le_hd p).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) ha.le)
      calc |‖g‖ - aLJ| / aLJ * ‖ev p‖ ≤ (11 / 20 * τ * aLJ) / aLJ * (aLJ * n) :=
            mul_le_mul (div_le_div_of_nonneg_right hgd ha.le) h4 (norm_nonneg _) (by positivity)
        _ = 11 / 20 * τ * aLJ * n := by field_simp
    have e : y j - y i - Q (ev p) = (y j - y i - lat g p) + (lat g p - Q (ev p)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans (le_trans ?_ hε))
    have hta : 0 ≤ τ * aLJ := by positivity
    have : 9 / 5 * ((n : ℝ) * (n + 1)) + 11 / 20 * n ≤ 11 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hta]
  refine ⟨Q, π, fun p hp => ?_, fun j hj => ?_⟩
  · rw [min_eq_left hεa]; exact (hπs p hp).2
  obtain ⟨p, hp⟩ := exists_near_lattice (Q.symm (y j - y i))
  have h1 : ‖y j - y i - Q (ev p)‖ ≤ 2 / 3 * aLJ := by
    have : y j - y i - Q (ev p) = Q (Q.symm (y j - y i) - ev p) := by
      rw [map_sub, Q.apply_symm_apply]
    rw [this, Q.norm_map]; exact hp
  have h2 : ‖ev p‖ ≤ R + aLJ := by
    have := norm_le_norm_add_norm_sub' (ev p) (Q.symm (y j - y i))
    rw [Q.symm.norm_map, norm_sub_rev (ev p)] at this
    linarith
  refine ⟨p, h2, ?_⟩
  obtain ⟨⟨μ, h⟩, e⟩ := hπs p h2
  by_contra hne
  have h5 := h.le_dist hτ (Ne.symm hne)
  have h4 : ‖y j - y (π p)‖ ≤ 11 / 12 * aLJ := by
    have e1 : y j - y (π p) = (y j - y i - Q (ev p)) - (y (π p) - y i - Q (ev p)) := by abel
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add h1 (e.trans hεa)).trans (le_of_eq ?_))
    ring
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [mul_pow] at h6
  have : 0 < aLJ ^ 2 := by positivity
  linarith

end LJ.Local
