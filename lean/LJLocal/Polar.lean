import LJLocal.PackingExact
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Angles in the plane

`uv θ` is the unit vector of argument `θ`.  `exists_sorted` numbers finitely many vectors, with
pairwise angles at least `α`, counterclockwise.
-/

open scoped Real

namespace LJ.Local

open LJ

noncomputable def uv (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

lemma uv_apply0 (θ : ℝ) : uv θ 0 = Real.cos θ := by simp [uv]
lemma uv_apply1 (θ : ℝ) : uv θ 1 = Real.sin θ := by simp [uv]

lemma norm_uv (θ : ℝ) : ‖uv θ‖ = 1 := by
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
  rw [norm_sq_coord, uv_apply0, uv_apply1, one_pow, Real.cos_sq_add_sin_sq]

lemma inner_uv (s t : ℝ) : inner ℝ (uv s) (uv t) = Real.cos (s - t) := by
  rw [inner_coord, uv_apply0, uv_apply0, uv_apply1, uv_apply1, Real.cos_sub]

lemma uv_add_two_pi (θ : ℝ) : uv (θ + 2 * π) = uv θ := by
  unfold uv; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma uv_sub_two_pi (θ : ℝ) : uv (θ - 2 * π) = uv θ := by
  unfold uv; rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]

lemma uv_add_pi (θ : ℝ) : uv (θ + π) = -uv θ := by
  ext i; fin_cases i <;> simp [uv, Real.cos_add_pi, Real.sin_add_pi]

lemma uv_add_int_mul (θ : ℝ) (n : ℤ) : uv (θ + n * (2 * π)) = uv θ := by
  unfold uv; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The argument, in `(-π, π]`. -/
noncomputable def ag (v : Plane) : ℝ := Complex.arg ⟨v 0, v 1⟩

lemma ag_mem (v : Plane) : -π < ag v ∧ ag v ≤ π := Complex.arg_mem_Ioc _

lemma eq_norm_smul_uv (v : Plane) : v = ‖v‖ • uv (ag v) := by
  have hn : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_sq_coord, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  have h1 := Complex.norm_mul_cos_arg (⟨v 0, v 1⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨v 0, v 1⟩ : ℂ)
  rw [hn] at h1 h2
  ext i
  fin_cases i
  · change v 0 = ‖v‖ * uv (ag v) 0
    rw [uv_apply0]; exact h1.symm
  · change v 1 = ‖v‖ * uv (ag v) 1
    rw [uv_apply1]; exact h2.symm

lemma inner_eq_cos (v w : Plane) : inner ℝ v w = ‖v‖ * ‖w‖ * Real.cos (ag v - ag w) := by
  conv_lhs => rw [eq_norm_smul_uv v, eq_norm_smul_uv w]
  rw [real_inner_smul_left, real_inner_smul_right, inner_uv]; ring

/-- Angles at least `α` in terms of arguments. -/
lemma arg_gap {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π)
    (h : inner ℝ v w ≤ Real.cos α * (‖v‖ * ‖w‖)) (hlt : ag v ≤ ag w) :
    α ≤ ag w - ag v ∧ ag w - ag v ≤ 2 * π - α := by
  have hp : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw)
  rw [inner_eq_cos, mul_comm] at h
  have hc : Real.cos (ag w - ag v) ≤ Real.cos α := by
    rw [← Real.cos_neg, neg_sub]; exact le_of_mul_le_mul_right h hp
  have b1 := ag_mem v
  have b2 := ag_mem w
  constructor
  · by_contra hcon
    exact absurd hc (not_le.mpr
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hπ (not_le.mp hcon)))
  · by_contra hcon
    have h3 : Real.cos (ag w - ag v) = Real.cos (2 * π - (ag w - ag v)) := by
      rw [Real.cos_two_pi_sub]
    rw [h3] at hc
    exact absurd hc (not_le.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [b1.1, b2.2]) hπ
      (by linarith [not_le.mp hcon])))

/-- Counterclockwise numbering of `n + 1` vectors with pairwise angles at least `α`. -/
theorem exists_sorted {ι : Type*} (T : Finset ι) (p : ι → Plane) {α : ℝ} (h0 : 0 < α)
    (hπ : α ≤ π) (hp : ∀ i ∈ T, p i ≠ 0)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → inner ℝ (p i) (p j) ≤ Real.cos α * (‖p i‖ * ‖p j‖))
    {n : ℕ} (hn : T.card = n + 1) :
    ∃ ν : Fin (n + 1) → ι, (∀ k, ν k ∈ T) ∧ (∀ i ∈ T, ∃ k, ν k = i) ∧
      ∀ k l : Fin (n + 1), k < l →
        ((l : ℕ) - (k : ℕ) : ℝ) * α ≤ ag (p (ν l)) - ag (p (ν k)) ∧
        ag (p (ν l)) - ag (p (ν k)) ≤ 2 * π - (n + 1 - ((l : ℕ) - (k : ℕ) : ℝ)) * α := by
  classical
  have hinj : Set.InjOn (fun i => ag (p i)) T := by
    intro i hi j hj e
    by_contra hne
    have := (arg_gap (hp i hi) (hp j hj) h0.le hπ (hsep i hi j hj hne) (le_of_eq e)).1
    dsimp only at e
    linarith
  set S : Finset ℝ := T.image fun i => ag (p i) with hS
  have hSc : S.card = n + 1 := by rw [hS, Finset.card_image_of_injOn hinj, hn]
  set e := S.orderEmbOfFin hSc with he
  have hmem : ∀ k, ∃ i ∈ T, ag (p i) = e k := fun k =>
    Finset.mem_image.mp (S.orderEmbOfFin_mem hSc k)
  choose ν hν1 hν2 using hmem
  have hmono : ∀ k l : Fin (n + 1), k < l → ag (p (ν k)) < ag (p (ν l)) := by
    intro k l hkl; rw [hν2, hν2]; exact e.strictMono hkl
  have hgap : ∀ k l : Fin (n + 1), k < l → α ≤ ag (p (ν l)) - ag (p (ν k)) ∧
      ag (p (ν l)) - ag (p (ν k)) ≤ 2 * π - α := by
    intro k l hkl
    have hne : ν k ≠ ν l := by
      intro h; have := hmono k l hkl; rw [h] at this; exact lt_irrefl _ this
    exact arg_gap (hp _ (hν1 k)) (hp _ (hν1 l)) h0.le hπ (hsep _ (hν1 k) _ (hν1 l) hne)
      (hmono k l hkl).le
  -- lower bound for all differences
  have hlow : ∀ (d : ℕ) (k l : Fin (n + 1)), (l : ℕ) = k + d →
      (d : ℝ) * α ≤ ag (p (ν l)) - ag (p (ν k)) := by
    intro d
    induction d with
    | zero =>
      intro k l h
      have : l = k := Fin.ext (by omega)
      rw [this]; simp
    | succ d ih =>
      intro k l h
      have hl := l.isLt
      set m : Fin (n + 1) := ⟨k + d, by omega⟩ with hm
      have h1 := ih k m rfl
      have h2 := (hgap m l (by rw [Fin.lt_def]; simp only [hm]; omega)).1
      push_cast
      linarith
  refine ⟨ν, hν1, fun i hi => ?_, fun k l hkl => ?_⟩
  · have : ag (p i) ∈ S := Finset.mem_image_of_mem _ hi
    obtain ⟨k, hk⟩ : ∃ k, e k = ag (p i) := by
      have hr := S.range_orderEmbOfFin hSc
      have : ag (p i) ∈ Set.range e := by rw [he, hr]; exact this
      exact this
    exact ⟨k, hinj (hν1 k) hi (by dsimp only; rw [hν2, hk])⟩
  · have hkl' : (k : ℕ) < l := hkl
    have hl := l.isLt
    have a1 := hlow (l - k) k l (by omega)
    rw [Nat.cast_sub hkl'.le] at a1
    refine ⟨a1, ?_⟩
    -- the whole range is at most `2π - α`
    set o : Fin (n + 1) := ⟨0, by omega⟩ with ho
    set z : Fin (n + 1) := ⟨n, by omega⟩ with hz
    have b1 := hlow k o k (by simp [ho])
    have b2 := hlow (n - l) l z (by simp only [hz]; omega)
    have b3 := (hgap o z (by rw [Fin.lt_def]; simp only [ho, hz]; omega)).2
    rw [Nat.cast_sub (by omega : (l : ℕ) ≤ n)] at b2
    nlinarith

/-- At most `n` vectors with pairwise angles larger than `2π/(n+1)`. -/
theorem card_le_of_angle {ι : Type*} (T : Finset ι) (p : ι → Plane) {α : ℝ} (hπ : α ≤ π) {n : ℕ}
    (hn : 1 ≤ n) (hα : 2 * π < (n + 1) * α) (hp : ∀ i ∈ T, p i ≠ 0)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → inner ℝ (p i) (p j) ≤ Real.cos α * (‖p i‖ * ‖p j‖)) :
    T.card ≤ n := by
  classical
  by_contra hcon
  have hpi := Real.pi_pos
  have h0 : 0 < α := by
    by_contra h
    have : (n + 1 : ℝ) * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  obtain ⟨T', hT', hc⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ T.card by omega)
  obtain ⟨ν, _, _, h⟩ := exists_sorted T' p h0 hπ (fun i hi => hp i (hT' hi))
    (fun i hi j hj => hsep i (hT' hi) j (hT' hj)) hc
  have h1 := h ⟨0, by omega⟩ ⟨n, by omega⟩ (by rw [Fin.lt_def]; simp only; omega)
  simp only [Nat.cast_zero, sub_zero] at h1
  have h2 := h1.1.trans h1.2
  nlinarith

end LJ.Local
