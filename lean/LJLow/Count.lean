import LJLow.Sites
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Lemma 12.3: counting sets with a given number of boundary bonds

* `InC`, `InH`: the classes `𝒞` and `ℋ`;
* `card_inC_le`, `card_inH_le`: at most `e^{2k}` sets contain a given site and have `k` bonds;
* `sum_exp_inC`, `sum_exp_inH`: the resulting bound for exponential sums;
* `card_le_bd`: `16 |A| ≤ b(A)²`.
-/

namespace LJ.Low

open Finset

/-- The class `𝒞`: finite nonempty connected sets without holes. -/
def InC (A : Finset Site) : Prop :=
  A.Nonempty ∧ PConn (A : Set Site) ∧ SConn (A : Set Site)ᶜ

/-- The class `ℋ`: finite nonempty `*`-connected sets with connected complement. -/
def InH (A : Finset Site) : Prop :=
  A.Nonempty ∧ SConn (A : Set Site) ∧ PConn (A : Set Site)ᶜ

/-! ### Coding of the boundary -/

/-- The three possible moves of the boundary walk. -/
def mv (i : Fin 3) (e : Site × Site) : Site × Site :=
  if i = 0 then (e.1, rot e.2) else if i = 1 then (e.1 + rot e.2, e.2)
    else (e.1 + e.2 + rot e.2, -rot e.2)

lemma exists_mv (D : Set Site) (e : Site × Site) : ∃ i, succB D e = mv i e := by
  obtain ⟨x, d⟩ := e
  rcases succB_cases D x d with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

/-- The walk given by a word. -/
def walkB (e : Site × Site) (w : ℕ → Fin 3) : ℕ → Site × Site
  | 0 => e
  | i + 1 => mv (w i) (walkB e w i)

lemma walkB_congr {e : Site × Site} {w w' : ℕ → Fin 3} {k : ℕ} (h : ∀ i < k, w i = w' i) :
    ∀ i ≤ k, walkB e w i = walkB e w' i := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    simp only [walkB]
    rw [ih (by omega), h i (by omega)]

/-- Extension of a finite word. -/
def ext0 {k : ℕ} (w : Fin k → Fin 3) (i : ℕ) : Fin 3 := if h : i < k then w ⟨i, h⟩ else 0

lemma exists_word {D : Set Site} (hD : PConn D) (hH : SConn Dᶜ) (hfin : (bondsOf D).Finite)
    {e : Site × Site} (he : e ∈ bondsOf D) {k : ℕ} (hk : (bondsOf D).ncard = k) :
    ∃ w : Fin k → Fin 3, bondsOf D = (walkB e (ext0 w)) '' {i | i < k} := by
  choose f hf using exists_mv D
  have h1 : ∀ i, walkB e (fun i => f ((succB D)^[i] e)) i = (succB D)^[i] e := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [walkB, ih, ← hf, Function.iterate_succ_apply']
  refine ⟨fun i => f ((succB D)^[i] e), ?_⟩
  have h2 : ∀ i < k, walkB e (ext0 fun i : Fin k => f ((succB D)^[i] e)) i = (succB D)^[i] e := by
    intro i hi
    rw [← h1 i]
    exact walkB_congr (k := k) (fun j hj => by simp [ext0, hj]) i hi.le
  have hmem : ∀ i, (succB D)^[i] e ∈ bondsOf D := by
    intro i
    induction i with
    | zero => exact he
    | succ i ih => rw [Function.iterate_succ_apply']; exact succB_mem ih
  ext e'
  constructor
  · intro h
    obtain ⟨i, hi, hi'⟩ := bonds_cycle hD hH hfin he e' h
    rw [hk] at hi
    exact ⟨i, hi, (h2 i hi).trans hi'⟩
  · rintro ⟨i, hi, rfl⟩
    rw [h2 i hi]
    exact hmem i

/-- A finite set is determined by its boundary bonds. -/
lemma eq_of_bondsOf {A B : Set Site} (hA : A.Finite) (hB : B.Finite)
    (h : bondsOf A = bondsOf B) : A = B := by
  have hstep : ∀ x y, Nbr x y → ((x ∈ A ↔ x ∈ B) ↔ (y ∈ A ↔ y ∈ B)) := by
    intro x y hxy
    obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp hxy
    have h1 : (x, d) ∈ bondsOf A ↔ (x, d) ∈ bondsOf B := by rw [h]
    have h2 : (x + d, -d) ∈ bondsOf A ↔ (x + d, -d) ∈ bondsOf B := by rw [h]
    simp only [bondsOf, Set.mem_ofPred_eq, hd, hd.neg, true_and, add_neg_cancel_right] at h1 h2
    tauto
  obtain ⟨z, hz⟩ := (hA.union hB).infinite_compl.nonempty
  have hz' : z ∈ A ↔ z ∈ B :=
    ⟨fun h => (hz (Or.inl h)).elim, fun h => (hz (Or.inr h)).elim⟩
  ext x
  have h1 := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (grid_reachable x z)
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz'
  | @head x y hxy _ ih => exact (hstep x y hxy.2.2).mpr ih

/-- The first bond to the right of `q`. -/
def startB (q : Site) (n : ℕ) : Site × Site := (q + n • ((1, 0) : Site), (1, 0))

lemma exists_start {A : Set Site} (hA : A.Finite) {q : Site} (hq : q ∈ A) :
    ∃ n < bd A, startB q n ∈ bondsOf A := by
  obtain ⟨n, hn, hn'⟩ := exists_exit hA (d := (1, 0)) (by decide) hq
  refine ⟨n, ?_, by simp [IsDir, startB], hn n le_rfl, ?_⟩
  · have h1 := proj_bd hA
    have h2 : n + 1 ≤ (Prod.fst '' A).ncard := by
      have h3 : ((fun k : ℕ => q.1 + k) '' {k | k < n + 1}).ncard = n + 1 := by
        rw [Set.ncard_image_of_injective _ (fun a b h => by simpa using h)]
        have : {k : ℕ | k < n + 1} = ((range (n + 1) : Finset ℕ) : Set ℕ) := by ext; simp
        rw [this, Set.ncard_coe_finset, card_range]
      rw [← h3]
      refine Set.ncard_le_ncard ?_ (hA.image _)
      rintro _ ⟨k, hk, rfl⟩
      have hk' : k < n + 1 := hk
      exact ⟨_, hn k (by omega), by simp⟩
    omega
  · show q + n • ((1, 0) : Site) + (1, 0) ∉ A
    rwa [add_assoc, ← succ_nsmul]

/-- The common part of the two counting statements. -/
lemma count_aux (h : Site × Site → Site × Site) (hinj : Function.Injective h)
    (D : Finset Site → Set Site) (q : Site) (k : ℕ) (F : Finset (Finset Site))
    (hF : ∀ A ∈ F, bondsOf (D A) = h '' bondsOf (A : Set Site) ∧ PConn (D A) ∧ SConn (D A)ᶜ ∧
      q ∈ A ∧ bd (A : Set Site) = k) : F.card ≤ k * 3 ^ k := by
  classical
  have key : ∀ A ∈ F, ∃ c : Fin k × (Fin k → Fin 3),
      bondsOf (D A) = (walkB (h (startB q c.1)) (ext0 c.2)) '' {i | i < k} := by
    intro A hA
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF A hA
    obtain ⟨n, hn, hn'⟩ := exists_start A.finite_toSet (mem_coe.mpr h4)
    rw [h5] at hn
    have hfin : (bondsOf (D A)).Finite := h1 ▸ (bondsOf_finite A.finite_toSet).image _
    obtain ⟨w, hw⟩ := exists_word h2 h3 hfin (e := h (startB q n))
      (h1 ▸ Set.mem_image_of_mem _ hn') (k := k)
      (by rw [h1, Set.ncard_image_of_injective _ hinj]; exact h5)
    exact ⟨(⟨n, hn⟩, w), hw⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  have hne : Nonempty (Fin k × (Fin k → Fin 3)) := ⟨(key A₀ hA₀).choose⟩
  choose! c hc using key
  have h1 : F.card ≤ (univ : Finset (Fin k × (Fin k → Fin 3))).card := by
    refine card_le_card_of_injOn c (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    intro A hA B hB hAB
    have h2 : bondsOf (D A) = bondsOf (D B) := by rw [hc A hA, hc B hB, hAB]
    rw [(hF A hA).1, (hF B hB).1] at h2
    exact coe_injective (eq_of_bondsOf A.finite_toSet B.finite_toSet (hinj.image_injective h2))
  simpa using h1

lemma mul_three_pow_le (k : ℕ) : ((k * 3 ^ k : ℕ) : ℝ) ≤ Real.exp (2 * k) := by
  have h1 : (6 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith
  have h2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc ((k * 3 ^ k : ℕ) : ℝ) = k * 3 ^ k := by push_cast; ring
    _ ≤ 2 ^ k * 3 ^ k := by gcongr
    _ = 6 ^ k := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 2 ^ k := by gcongr
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Lemma 12.3**, the class `𝒞`. -/
theorem card_inC_le (q : Site) (k : ℕ) (F : Finset (Finset Site))
    (hF : ∀ A ∈ F, InC A ∧ q ∈ A ∧ bd (A : Set Site) = k) : (F.card : ℝ) ≤ Real.exp (2 * k) := by
  refine le_trans ?_ (mul_three_pow_le k)
  exact_mod_cast count_aux id Function.injective_id (fun A => (A : Set Site)) q k F fun A hA =>
    ⟨by simp, (hF A hA).1.2.1, (hF A hA).1.2.2, (hF A hA).2⟩

/-- **Lemma 12.3**, the class `ℋ`. -/
theorem card_inH_le (q : Site) (k : ℕ) (F : Finset (Finset Site))
    (hF : ∀ A ∈ F, InH A ∧ q ∈ A ∧ bd (A : Set Site) = k) : (F.card : ℝ) ≤ Real.exp (2 * k) := by
  refine le_trans ?_ (mul_three_pow_le k)
  exact_mod_cast count_aux flip flip_injective (fun A => (A : Set Site)ᶜ) q k F fun A hA =>
    ⟨bondsOf_compl _, (hF A hA).1.2.2, by rw [compl_compl]; exact (hF A hA).1.2.1, (hF A hA).2⟩

/-- Exponential sums. -/
lemma sum_exp_aux (F : Finset (Finset Site)) (k₀ : ℕ)
    (hc : ∀ k, ((F.filter fun A : Finset Site => bd (A : Set Site) = k).card : ℝ) ≤ Real.exp (2 * k))
    (hk : ∀ A ∈ F, k₀ ≤ bd (A : Set Site)) {t : ℝ} (ht : 3 ≤ t) :
    ∑ A ∈ F, Real.exp (-t * bd (A : Set Site)) ≤ 2 * Real.exp (-(t - 2) * k₀) := by
  classical
  set K := F.sup fun A : Finset Site => bd (A : Set Site)
  have h1 : ∀ A ∈ F, bd (A : Set Site) ∈ Ico k₀ (K + 1) := fun A hA =>
    mem_Ico.mpr ⟨hk A hA, Nat.lt_succ_of_le (le_sup (f := fun A : Finset Site => bd (A : Set Site)) hA)⟩
  rw [← sum_fiberwise_of_maps_to h1]
  have h2 : ∀ k ∈ Ico k₀ (K + 1), ∑ A ∈ F.filter (fun A : Finset Site => bd (A : Set Site) = k),
      Real.exp (-t * bd (A : Set Site)) ≤ Real.exp (-(t - 2)) ^ k := by
    intro k _
    rw [sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2], sum_const, nsmul_eq_mul]
    calc _ ≤ Real.exp (2 * k) * Real.exp (-t * k) := by gcongr; exact hc k
      _ = Real.exp (-(t - 2)) ^ k := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  refine (sum_le_sum h2).trans ?_
  set r := Real.exp (-(t - 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hr : r ≤ 1 / 2 := by
    have h3 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 := Real.exp_neg_one_lt_d9
    linarith
  have h3 : ∑ k ∈ Ico k₀ (K + 1), r ^ k ≤ r ^ k₀ / (1 - r) := by
    refine geom_sum_Ico_le_of_lt_one hr0.le (by linarith)
  refine h3.trans ?_
  have h4 : Real.exp (-(t - 2) * k₀) = r ^ k₀ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h4, div_le_iff₀ (by linarith)]
  nlinarith [pow_pos hr0 k₀]

theorem sum_exp_inC (q : Site) (F : Finset (Finset Site)) (k₀ : ℕ)
    (hF : ∀ A ∈ F, InC A ∧ q ∈ A ∧ k₀ ≤ bd (A : Set Site)) {t : ℝ} (ht : 3 ≤ t) :
    ∑ A ∈ F, Real.exp (-t * bd (A : Set Site)) ≤ 2 * Real.exp (-(t - 2) * k₀) :=
  sum_exp_aux F k₀ (fun k => card_inC_le q k _ fun A hA =>
    ⟨(hF A (mem_filter.mp hA).1).1, (hF A (mem_filter.mp hA).1).2.1, (mem_filter.mp hA).2⟩)
    (fun A hA => (hF A hA).2.2) ht

theorem sum_exp_inH (q : Site) (F : Finset (Finset Site)) (k₀ : ℕ)
    (hF : ∀ A ∈ F, InH A ∧ q ∈ A ∧ k₀ ≤ bd (A : Set Site)) {t : ℝ} (ht : 3 ≤ t) :
    ∑ A ∈ F, Real.exp (-t * bd (A : Set Site)) ≤ 2 * Real.exp (-(t - 2) * k₀) :=
  sum_exp_aux F k₀ (fun k => card_inH_le q k _ fun A hA =>
    ⟨(hF A (mem_filter.mp hA).1).1, (hF A (mem_filter.mp hA).1).2.1, (mem_filter.mp hA).2⟩)
    (fun A hA => (hF A hA).2.2) ht

/-- `|A| ≤ b(A)²/16`. -/
theorem card_le_bd (A : Finset Site) : 16 * A.card ≤ bd (A : Set Site) ^ 2 := by
  classical
  have h1 := proj_bd A.finite_toSet
  have h2 : A.card ≤ (A.image Prod.fst).card * (A.image Prod.snd).card := by
    rw [← card_product]
    exact card_le_card fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  rw [← coe_image, ← coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset] at h1
  set a := (A.image Prod.fst).card
  set b := (A.image Prod.snd).card
  calc 16 * A.card ≤ 16 * (a * b) := by gcongr
    _ ≤ (2 * (a + b)) ^ 2 := by nlinarith [two_mul_le_add_sq a b]
    _ ≤ _ := Nat.pow_le_pow_left h1 2

end LJ.Low
