import LJLow.StatementCrit
import LJLow.Struct
import LJLow.Planar
import LJLocal.SoftRate

/-!
# Patterns: the lattice ball `P` and the propagation from one edge

Every site of `P` is reached from the edge `0, e₀` through triangles of `P`.  Hence a map of `P` into the plane whose nearest
neighbour distances are close to `ℓ` and whose triangles are positively oriented is close to the restriction of a similarity.
-/

open Set

namespace LJ.Low

open LJ LowStatement
open LJ.Local (eu rot6 rp lat cross lat_eu lat_sub hex_step)

/-! ### The ball `P` -/

lemma mem_patSet {R : ℕ} {v : Site} : v ∈ patSet R ↔
    ((-(R : ℤ) ≤ v.1 ∧ v.1 ≤ R) ∧ -(R : ℤ) ≤ v.2 ∧ v.2 ≤ R) ∧ -(R : ℤ) ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ R := by
  unfold patSet hexLen
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, max_le_iff, max_le_iff, abs_le, abs_le, abs_le]
  tauto

lemma zero_mem_patSet (R : ℕ) : (0 : Site) ∈ patSet R := by
  rw [mem_patSet]; simp

lemma mem_patSet_iff {R : ℕ} {v : Site} : v ∈ patSet R ↔ hexLen v ≤ R := by
  rw [mem_patSet]; unfold hexLen
  rw [max_le_iff, max_le_iff, abs_le, abs_le, abs_le]

lemma rot60_add (v w : Site) : rot60 (v + w) = rot60 v + rot60 w := by
  unfold rot60; ext <;> simp <;> ring

lemma rot60_zero : rot60 0 = 0 := by unfold rot60; simp

lemma rot60_eu (k : Fin 6) : rot60 (eu k) = eu (k + 1) := by revert k; decide

lemma rot60_inj : Function.Injective rot60 := fun v w h => by
  unfold rot60 at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Prod.ext (by omega) (by omega)

lemma rot60_mem {R : ℕ} {v : Site} : rot60 v ∈ patSet R ↔ v ∈ patSet R := by
  rw [mem_patSet, mem_patSet]; unfold rot60; dsimp only; omega

lemma eu_mem_patSet {R : ℕ} (hR : 1 ≤ R) (k : Fin 6) : eu k ∈ patSet R := by
  have hR' : (1 : ℤ) ≤ R := by exact_mod_cast hR
  rw [mem_patSet]
  fin_cases k <;> simp [eu] <;> omega

/-- The sites which are reached from the edge `0, e₀` through triangles of `P`. -/
inductive Rch (R : ℕ) : Site → Prop
  | zero : Rch R 0
  | one : Rch R (eu 0)
  | up (v : Site) (k : Fin 6) : v ∈ patSet R → v + eu k ∈ patSet R → v + eu (k + 1) ∈ patSet R →
      Rch R v → Rch R (v + eu k) → Rch R (v + eu (k + 1))

lemma Rch.tri {R : ℕ} (k : Fin 6) {p q r : Site} (hq : q = p + eu k) (hr : r = p + eu (k + 1)) (h1 : p ∈ patSet R)
    (h2 : q ∈ patSet R) (h3 : r ∈ patSet R) (h4 : Rch R p) (h5 : Rch R q) : Rch R r := by
  subst hq hr; exact Rch.up p k h1 h2 h3 h4 h5

lemma rch_eu {R : ℕ} (hR : 1 ≤ R) (k : Fin 6) : Rch R (eu k) := by
  have h : ∀ k : Fin 6, Rch R (eu k) → Rch R (eu (k + 1)) := fun k hk =>
    Rch.tri k (p := 0) (q := eu k) (zero_add _).symm (zero_add _).symm (zero_mem_patSet R) (eu_mem_patSet hR _)
      (eu_mem_patSet hR _) Rch.zero hk
  have h0 := Rch.one (R := R)
  have h1 := h 0 h0
  have h2 := h 1 h1
  have h3 := h 2 h2
  have h4 := h 3 h3
  have h5 := h 4 h4
  fin_cases k
  exacts [h0, h1, h2, h3, h4, h5]

lemma rch_all {R : ℕ} (hR : 1 ≤ R) {v : Site} (hv : v ∈ patSet R) : Rch R v := by
  have e0 : eu 0 = (1, 0) := rfl
  have e1 : eu 1 = (0, 1) := rfl
  have e2 : eu 2 = (-1, 1) := rfl
  have e3 : eu 3 = (-1, 0) := rfl
  have e4 : eu 4 = (0, -1) := rfl
  have e5 : eu 5 = (1, -1) := rfl
  have key : ∀ d : ℕ, d ≤ R → ∀ v ∈ patSet d, Rch R v := by
    intro d
    induction d with
    | zero =>
      intro _ v hv
      rw [mem_patSet] at hv
      have : v = 0 := Prod.ext (by simp at hv ⊢; omega) (by simp at hv ⊢; omega)
      rw [this]; exact Rch.zero
    | succ d ih =>
      intro hd
      have ih := ih (by omega)
      have hsub : ∀ w ∈ patSet (d + 1), w ∈ patSet R := fun w hw => by
        rw [mem_patSet] at hw ⊢; push_cast at hw; omega
      have hsub' : ∀ w ∈ patSet d, w ∈ patSet R := fun w hw => by
        rw [mem_patSet] at hw ⊢; omega
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · intro v hv
        rw [mem_patSet] at hv
        obtain ⟨a, b⟩ := v
        simp only [zero_add, Nat.cast_one] at hv
        have h : (a, b) = 0 ∨ ∃ k, (a, b) = eu k := by
          have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
          have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · omega
          · exact Or.inr ⟨3, rfl⟩
          · exact Or.inr ⟨2, rfl⟩
          · exact Or.inr ⟨4, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨1, rfl⟩
          · exact Or.inr ⟨5, rfl⟩
          · exact Or.inr ⟨0, rfl⟩
          · omega
        rcases h with h | ⟨k, h⟩ <;> rw [h]
        exacts [Rch.zero, rch_eu hR k]
      -- sites which are not on the axes
      have hA : ∀ a b : ℤ, (a, b) ∈ patSet (d + 1) → a ≠ 0 → b ≠ 0 → a + b ≠ 0 → Rch R (a, b) := by
        intro a b hv ha hb hab
        have hvR := hsub _ hv
        rw [mem_patSet] at hv
        push_cast at hv
        have hm : ∀ x y : ℤ, ((-(d : ℤ) ≤ x ∧ x ≤ d) ∧ -(d : ℤ) ≤ y ∧ y ≤ d) ∧ -(d : ℤ) ≤ x + y ∧ x + y ≤ d →
            (x, y) ∈ patSet d := fun x y h => mem_patSet.mpr h
        by_cases c0 : 0 < a <;> by_cases c1 : 0 < b
        · have p1 := hm (a - 1) b (by omega)
          have p2 := hm a (b - 1) (by omega)
          exact Rch.tri 5 (by rw [e5]; ext <;> simp <;> ring) (by change _ = _ + eu 0; rw [e0]; ext <;> simp) (hsub' _ p1)
            (hsub' _ p2) hvR (ih _ p1) (ih _ p2)
        · by_cases c2 : 0 < a + b
          · have p1 := hm (a - 1) (b + 1) (by omega)
            have p2 := hm (a - 1) b (by omega)
            exact Rch.tri 4 (by rw [e4]; ext <;> simp) (by change _ = _ + eu 5; rw [e5]; ext <;> simp) (hsub' _ p1)
              (hsub' _ p2) hvR (ih _ p1) (ih _ p2)
          · have p1 := hm a (b + 1) (by omega)
            have p2 := hm (a - 1) (b + 1) (by omega)
            exact Rch.tri 3 (by rw [e3]; ext <;> simp <;> ring) (by change _ = _ + eu 4; rw [e4]; ext <;> simp) (hsub' _ p1)
              (hsub' _ p2) hvR (ih _ p1) (ih _ p2)
        · by_cases c2 : 0 < a + b
          · have p1 := hm a (b - 1) (by omega)
            have p2 := hm (a + 1) (b - 1) (by omega)
            exact Rch.tri 0 (by rw [e0]; ext <;> simp) (by change _ = _ + eu 1; rw [e1]; ext <;> simp) (hsub' _ p1)
              (hsub' _ p2) hvR (ih _ p1) (ih _ p2)
          · have p1 := hm (a + 1) (b - 1) (by omega)
            have p2 := hm (a + 1) b (by omega)
            exact Rch.tri 1 (by rw [e1]; ext <;> simp) (by change _ = _ + eu 2; rw [e2]; ext <;> simp) (hsub' _ p1)
              (hsub' _ p2) hvR (ih _ p1) (ih _ p2)
        · have p1 := hm (a + 1) b (by omega)
          have p2 := hm a (b + 1) (by omega)
          exact Rch.tri 2 (by rw [e2]; ext <;> simp <;> ring) (by change _ = _ + eu 3; rw [e3]; ext <;> simp) (hsub' _ p1)
            (hsub' _ p2) hvR (ih _ p1) (ih _ p2)
      rintro ⟨a, b⟩ hv
      by_cases h0 : (a, b) ∈ patSet d
      · exact ih _ h0
      have hvR := hsub _ hv
      have hv' := hv
      rw [mem_patSet] at hv' h0
      push_cast at hv'
      dsimp only at hv' h0
      have hd0' : (1 : ℤ) ≤ d := by exact_mod_cast hd0
      have hm : ∀ x y : ℤ, ((-(d : ℤ) ≤ x ∧ x ≤ d) ∧ -(d : ℤ) ≤ y ∧ y ≤ d) ∧ -(d : ℤ) ≤ x + y ∧ x + y ≤ d →
          (x, y) ∈ patSet d := fun x y h => mem_patSet.mpr h
      have hm' : ∀ x y : ℤ, ((-((d : ℤ) + 1) ≤ x ∧ x ≤ d + 1) ∧ -((d : ℤ) + 1) ≤ y ∧ y ≤ d + 1) ∧ -((d : ℤ) + 1) ≤ x + y ∧
          x + y ≤ d + 1 → (x, y) ∈ patSet (d + 1) := fun x y h => mem_patSet.mpr (by push_cast; exact h)
      by_cases ha : a = 0
      · subst ha
        rcases lt_or_gt_of_ne (show b ≠ 0 by omega) with hb | hb
        · have p1 := hm 0 (b + 1) (by omega)
          have p2 := hm' (-1) (b + 1) (by omega)
          exact Rch.tri 3 (q := (-1, b + 1)) (by rw [e3]; ext <;> simp) (by change _ = _ + eu 4; rw [e4]; ext <;> simp) (hsub' _ p1)
            (hsub _ p2) hvR (ih _ p1) (hA _ _ p2 (by omega) (by omega) (by omega))
        · have p1 := hm 0 (b - 1) (by omega)
          have p2 := hm' 1 (b - 1) (by omega)
          exact Rch.tri 0 (q := (1, b - 1)) (by rw [e0]; ext <;> simp) (by change _ = _ + eu 1; rw [e1]; ext <;> simp) (hsub' _ p1)
            (hsub _ p2) hvR (ih _ p1) (hA _ _ p2 (by omega) (by omega) (by omega))
      by_cases hb : b = 0
      · subst hb
        rcases lt_or_gt_of_ne ha with ha | ha
        · have p1 := hm (a + 1) 0 (by omega)
          have p2 := hm' a 1 (by omega)
          exact Rch.tri 2 (q := (a, 1)) (by rw [e2]; ext <;> simp) (by change _ = _ + eu 3; rw [e3]; ext <;> simp) (hsub' _ p1)
            (hsub _ p2) hvR (ih _ p1) (hA _ _ p2 (by omega) (by omega) (by omega))
        · have p1 := hm (a - 1) 0 (by omega)
          have p2 := hm' a (-1) (by omega)
          exact Rch.tri 5 (q := (a, -1)) (by rw [e5]; ext <;> simp) (by change _ = _ + eu 0; rw [e0]; ext <;> simp) (hsub' _ p1)
            (hsub _ p2) hvR (ih _ p1) (hA _ _ p2 (by omega) (by omega) (by omega))
      by_cases hab : a + b = 0
      · obtain rfl : b = -a := by omega
        rcases lt_or_gt_of_ne ha with ha | ha
        · have p1 := hm (a + 1) (-a - 1) (by omega)
          have p2 := hm' (a + 1) (-a) (by omega)
          exact Rch.tri 1 (q := (a + 1, -a)) (by rw [e1]; ext <;> simp) (by change _ = _ + eu 2; rw [e2]; ext <;> simp) (hsub' _ p1)
            (hsub _ p2) hvR (ih _ p1) (hA _ _ p2 (by omega) (by omega) (by omega))
        · have p1 := hm (a - 1) (-a + 1) (by omega)
          have p2 := hm' (a - 1) (-a) (by omega)
          exact Rch.tri 4 (q := (a - 1, -a)) (by rw [e4]; ext <;> simp) (by change _ = _ + eu 5; rw [e5]; ext <;> simp) (hsub' _ p1)
            (hsub _ p2) hvR (ih _ p1) (hA _ _ p2 (by omega) (by omega) (by omega))
      · exact hA a b hv ha hb hab
  exact key R le_rfl v hv

/-! ### Comparison with a similarity -/

lemma lat_rot60 (g : Plane) (v : Site) : lat g (rot60 v) = rot6 (lat g v) := by
  unfold lat rot60
  rw [map_add, map_smul, map_smul, LJ.Local.rot6_rot6]
  push_cast
  module

lemma lat_zero' (g : Plane) : lat g 0 = 0 := by unfold lat; simp

lemma lat_eu0 (g : Plane) : lat g (eu 0) = g := lat_eu g 0

/-- **Propagation.**  The constant depends only on the site. -/
lemma pat_model {R : ℕ} {v : Site} (hv : Rch R v) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (ℓ s : ℝ) (Φ : Site → Plane), 0 < ℓ → 0 ≤ s → s ≤ 1 / 50 →
    (∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → |‖Φ (v + eu k) - Φ v‖ ^ 2 - ℓ ^ 2| ≤ s * ℓ ^ 2) →
    (∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → v + eu (k + 1) ∈ patSet R →
      0 < cross (Φ (v + eu k) - Φ v) (Φ (v + eu (k + 1)) - Φ v)) →
    ‖Φ v - Φ 0 - lat (Φ (eu 0) - Φ 0) v‖ ≤ c * s * ℓ := by
  induction hv with
  | zero => exact ⟨0, le_rfl, fun ℓ s Φ _ _ _ _ _ => by simp [lat_zero']⟩
  | one => exact ⟨0, le_rfl, fun ℓ s Φ _ _ _ _ _ => by rw [lat_eu0]; simp⟩
  | up v k h1 h2 h3 _ _ ih1 ih2 =>
    obtain ⟨c1, hc1, i1⟩ := ih1
    obtain ⟨c2, hc2, i2⟩ := ih2
    refine ⟨2 * c1 + c2 + 6 / 5, by positivity, fun ℓ s Φ hℓ hs0 hs hn ho => ?_⟩
    have j1 := i1 ℓ s Φ hℓ hs0 hs hn ho
    have j2 := i2 ℓ s Φ hℓ hs0 hs hn ho
    set g := Φ (eu 0) - Φ 0 with hg
    have e1 : v + eu (k + 1) = v + eu k + eu (k + 2) := by
      have := LJ.Local.eu_add_two k
      rw [this]; abel
    have h4 := hex_step (u := Φ (v + eu k) - Φ v) (v := Φ (v + eu (k + 1)) - Φ v) hℓ hs0 hs (hn v h1 k h2) (hn v h1 _ h3)
      (by
        rw [sub_sub_sub_cancel_right, e1]
        exact hn _ h2 (k + 2) (e1 ▸ h3)) (ho v h1 k h2 h3)
    have e2 : Φ (v + eu (k + 1)) - Φ 0 - lat g (v + eu (k + 1)) =
        (Φ v - Φ 0 - lat g v) + (Φ (v + eu (k + 1)) - Φ v - rot6 (Φ (v + eu k) - Φ v)) +
          rot6 ((Φ (v + eu k) - Φ 0 - lat g (v + eu k)) - (Φ v - Φ 0 - lat g v)) := by
      rw [lat_add, lat_add, ← rot60_eu, lat_rot60]
      simp only [map_sub, map_add]
      abel
    rw [e2]
    refine norm_add₃_le.trans ?_
    rw [rot6.norm_map]
    have h5 := norm_sub_le (Φ (v + eu k) - Φ 0 - lat g (v + eu k)) (Φ v - Φ 0 - lat g v)
    linarith

/-- The constant for `P`. -/
lemma exists_patC {R : ℕ} (hR : 1 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ s : ℝ) (Φ : Site → Plane), 0 < ℓ → 0 ≤ s → s ≤ 1 / 50 →
    (∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → |‖Φ (v + eu k) - Φ v‖ ^ 2 - ℓ ^ 2| ≤ s * ℓ ^ 2) →
    (∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → v + eu (k + 1) ∈ patSet R →
      0 < cross (Φ (v + eu k) - Φ v) (Φ (v + eu (k + 1)) - Φ v)) →
    ∀ v ∈ patSet R, ‖Φ v - Φ 0 - lat (Φ (eu 0) - Φ 0) v‖ ≤ C * s * ℓ := by
  choose! c hc h using fun (v : Site) (hv : v ∈ patSet R) => pat_model (rch_all hR hv)
  refine ⟨∑ v ∈ patSet R, c v, Finset.sum_nonneg hc, fun ℓ s Φ hℓ hs0 hs hn ho v hv => (h v hv ℓ s Φ hℓ hs0 hs hn ho).trans ?_⟩
  have := Finset.single_le_sum hc hv
  gcongr

/-- **Rigidity**: a kernel which annihilates the affine functions is small on `Φ`. -/
lemma ker_model {R : ℕ} (hR : 1 ≤ R) (k : Site → ℝ) (h0 : ∑ v ∈ patSet R, k v = 0) (h1 : ∑ v ∈ patSet R, k v * v.1 = 0)
    (h2 : ∑ v ∈ patSet R, k v * v.2 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ s : ℝ) (Φ : Site → Plane), 0 < ℓ → 0 ≤ s → s ≤ 1 / 50 →
    (∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → |‖Φ (v + eu k) - Φ v‖ ^ 2 - ℓ ^ 2| ≤ s * ℓ ^ 2) →
    (∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R → v + eu (k + 1) ∈ patSet R →
      0 < cross (Φ (v + eu k) - Φ v) (Φ (v + eu (k + 1)) - Φ v)) →
    ‖∑ v ∈ patSet R, k v • Φ v‖ ≤ C * s * ℓ := by
  obtain ⟨C, hC, h⟩ := exists_patC hR
  refine ⟨(∑ v ∈ patSet R, |k v|) * C, mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hC,
    fun ℓ s Φ hℓ hs0 hs hn ho => ?_⟩
  have h3 := h ℓ s Φ hℓ hs0 hs hn ho
  set g := Φ (eu 0) - Φ 0
  have e1 : ∑ v ∈ patSet R, k v • Φ v = ∑ v ∈ patSet R, k v • (Φ v - Φ 0 - lat g v) := by
    have e2 : ∑ v ∈ patSet R, k v • lat g v = 0 := by
      have e3 : ∀ v : Site, k v • lat g v = (k v * v.1) • g + (k v * v.2) • rot6 g := fun v => by
        unfold lat; rw [smul_add, smul_smul, smul_smul]
      rw [Finset.sum_congr rfl fun v _ => e3 v, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, h1, h2]
      simp
    have e4 : ∑ v ∈ patSet R, k v • Φ 0 = 0 := by rw [← Finset.sum_smul, h0, zero_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [e2, e4, sub_zero, sub_zero]
  rw [e1, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (h3 v hv) (abs_nonneg _)

end LJ.Low
