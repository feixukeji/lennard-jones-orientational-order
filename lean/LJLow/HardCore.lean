import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hard-core gases and Finner's inequality

* `gas R K S`: the sum of `∏ K` over the pairwise compatible subsets of the finite set `S`;
* `gas_insert`, `gas_mono`, `gas_union`, `gas_union_le`, `gas_le_mul`;
* `cover`: Lemma 12.4;
* `finner`: Finner's (Shearer's) inequality for sums over the subsets of a finite set.  It replaces
  the entropy estimates and the cluster expansion of Section 14.
-/

namespace LJ.Low

open Finset

section gas

variable {P : Type*} [DecidableEq P]

open Classical in
/-- The partition function of a hard-core gas. -/
noncomputable def gas (R : P → P → Prop) (K : P → ℝ) (S : Finset P) : ℝ :=
  ∑ X ∈ S.powerset.filter (fun X : Finset P => (X : Set P).Pairwise R), ∏ a ∈ X, K a

variable {R : P → P → Prop} {K : P → ℝ}

omit [DecidableEq P] in
lemma gas_empty : gas R K ∅ = 1 := by
  classical
  have h : ((∅ : Finset P).powerset.filter fun X : Finset P => (X : Set P).Pairwise R) = {∅} := by
    ext X
    simp only [powerset_empty, mem_filter, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; simp⟩⟩
  rw [gas, h, sum_singleton, prod_empty]

omit [DecidableEq P] in
lemma gas_mono (hK : ∀ a, 0 ≤ K a) {S S' : Finset P} (h : S ⊆ S') : gas R K S ≤ gas R K S' := by
  classical
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => prod_nonneg fun a _ => hK a
  intro X hX
  rw [mem_filter, mem_powerset] at *
  exact ⟨hX.1.trans h, hX.2⟩

omit [DecidableEq P] in
lemma one_le_gas (hK : ∀ a, 0 ≤ K a) (S : Finset P) : 1 ≤ gas R K S := by
  rw [← gas_empty (R := R) (K := K)]
  exact gas_mono hK (empty_subset S)

open Classical in
/-- Deletion and contraction. -/
lemma gas_insert (hR : ∀ a b, R a b → R b a) {S : Finset P} {a : P} (ha : a ∉ S) :
    gas R K (insert a S) = gas R K S + K a * gas R K (S.filter (R a)) := by
  rw [gas, gas, gas, powerset_insert, filter_union, sum_union, mul_sum]
  · congr 1
    rw [filter_image, sum_image]
    · symm
      have h : (S.filter (R a)).powerset.filter (fun X : Finset P => (X : Set P).Pairwise R) =
          S.powerset.filter fun X => ((insert a X : Finset P) : Set P).Pairwise R := by
        ext X
        simp only [mem_filter, mem_powerset, coe_insert]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1.trans (filter_subset _ _), ?_⟩
          refine Set.Pairwise.insert h2 fun b hb _ => ?_
          have := (mem_filter.mp (h1 hb)).2
          exact ⟨this, hR _ _ this⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun b hb => mem_filter.mpr ⟨h1 hb, ?_⟩, h2.mono (Set.subset_insert _ _)⟩
          exact h2 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hb)
            (fun h => ha (h ▸ h1 hb))
      rw [h]
      refine sum_congr rfl fun X hX => ?_
      have h1 : a ∉ X := fun h' => ha (mem_powerset.mp (mem_filter.mp hX).1 h')
      rw [prod_insert h1]
    · intro X hX Y hY hXY
      have h1 : a ∉ X := fun h' => ha (mem_powerset.mp (mem_filter.mp hX).1 h')
      have h2 : a ∉ Y := fun h' => ha (mem_powerset.mp (mem_filter.mp hY).1 h')
      rw [← erase_insert h1, ← erase_insert h2]
      exact congrArg (fun Z => erase Z a) hXY
  · rw [disjoint_left]
    intro X hX hX'
    obtain ⟨Y, _, rfl⟩ := mem_image.mp (mem_filter.mp hX').1
    exact ha (mem_powerset.mp (mem_filter.mp hX).1 (mem_insert_self _ _))

/-- Two sets of mutually compatible elements. -/
lemma gas_union (hR : ∀ a b, R a b → R b a) {S T : Finset P} (hd : Disjoint S T)
    (h : ∀ a ∈ S, ∀ b ∈ T, R a b) : gas R K (S ∪ T) = gas R K S * gas R K T := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [empty_union, gas_empty, one_mul]
    · subst hn
      have h1 : S = insert a (S.erase a) := (insert_erase ha).symm
      have hlt : (S.erase a).card < S.card := card_erase_lt_of_mem ha
      have hda : Disjoint (S.erase a) T := disjoint_of_subset_left (erase_subset _ _) hd
      have ha' : a ∉ S.erase a ∪ T := by
        rw [mem_union, not_or]
        exact ⟨notMem_erase a S, fun h' => disjoint_left.mp hd ha h'⟩
      have h2 : (S.erase a ∪ T).filter (R a) = (S.erase a).filter (R a) ∪ T := by
        rw [filter_union, filter_true_of_mem (s := T) fun b hb => h a ha b hb]
      have h3 := ih _ hlt hda (fun b hb => h b (mem_of_mem_erase hb)) rfl
      have h4 := ih _ ((card_filter_le _ (R a)).trans_lt hlt)
        (disjoint_of_subset_left (filter_subset _ _) hda)
        (fun b hb => h b (mem_of_mem_erase (mem_filter.mp hb).1)) rfl
      rw [h1, insert_union, gas_insert hR ha', h2, h3, h4, gas_insert hR (notMem_erase a S)]
      ring

open Classical in
lemma gas_union_le (hR : ∀ a b, R a b → R b a) (hK : ∀ a, 0 ≤ K a) (S T : Finset P) :
    gas R K (S ∪ T) ≤ gas R K S + ∑ a ∈ T, K a * gas R K ((S ∪ T).filter (R a)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hmono : ∀ b, gas R K ((S ∪ T).filter (R b)) ≤ gas R K ((S ∪ insert a T).filter (R b)) :=
      fun b => gas_mono hK (filter_subset_filter _ (union_subset_union_right (subset_insert _ _)))
    have h1 : ∑ b ∈ T, K b * gas R K ((S ∪ T).filter (R b)) ≤
        ∑ b ∈ T, K b * gas R K ((S ∪ insert a T).filter (R b)) :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hmono b) (hK b)
    rw [sum_insert ha]
    have h2 : 0 ≤ K a * gas R K ((S ∪ insert a T).filter (R a)) :=
      mul_nonneg (hK a) (zero_le_one.trans (one_le_gas hK _))
    by_cases haS : a ∈ S
    · have h3 : S ∪ insert a T = S ∪ T := by
        ext b; simp only [mem_union, mem_insert]
        constructor
        · rintro (h | rfl | h)
          exacts [Or.inl h, Or.inl haS, Or.inr h]
        · rintro (h | h)
          exacts [Or.inl h, Or.inr (Or.inr h)]
      rw [h3] at h1 h2 ⊢
      linarith
    · have h3 : S ∪ insert a T = insert a (S ∪ T) := by rw [union_insert]
      have h4 : a ∉ S ∪ T := by rw [mem_union, not_or]; exact ⟨haS, ha⟩
      have h5 := gas_insert (K := K) hR h4
      have h6 := mul_le_mul_of_nonneg_left (hmono a) (hK a)
      rw [← h3] at h5
      linarith

/-- Adding elements costs at most a factor `1 + K` each. -/
lemma gas_le_mul (hR : ∀ a b, R a b → R b a) (hK : ∀ a, 0 ≤ K a) {S S' : Finset P} (h : S ⊆ S') :
    gas R K S' ≤ gas R K S * Real.exp (∑ a ∈ S' \ S, K a) := by
  classical
  suffices key : ∀ T : Finset P, Disjoint S T →
      gas R K (S ∪ T) ≤ gas R K S * Real.exp (∑ a ∈ T, K a) by
    have := key (S' \ S) disjoint_sdiff
    rwa [union_sdiff_of_subset h] at this
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    intro hd
    rw [disjoint_insert_right] at hd
    have h4 : a ∉ S ∪ T := by rw [mem_union, not_or]; exact ⟨hd.1, ha⟩
    rw [union_insert, gas_insert hR h4, sum_insert ha, Real.exp_add]
    have h1 := ih hd.2
    have h2 : gas R K ((S ∪ T).filter (R a)) ≤ gas R K (S ∪ T) := gas_mono hK (filter_subset _ _)
    have h3 : 0 ≤ gas R K (S ∪ T) := zero_le_one.trans (one_le_gas hK _)
    calc gas R K (S ∪ T) + K a * gas R K ((S ∪ T).filter (R a))
        ≤ gas R K (S ∪ T) + K a * gas R K (S ∪ T) := by
          have := mul_le_mul_of_nonneg_left h2 (hK a); linarith
      _ = (K a + 1) * gas R K (S ∪ T) := by ring
      _ ≤ Real.exp (K a) * (gas R K S * Real.exp (∑ a ∈ T, K a)) :=
          mul_le_mul (Real.add_one_le_exp _) h1 h3 (Real.exp_pos _).le
      _ = _ := by ring

omit [DecidableEq P] in
lemma gas_congr {K' : P → ℝ} {S : Finset P} (h : ∀ a ∈ S, K a = K' a) :
    gas R K S = gas R K' S := by
  classical
  refine sum_congr rfl fun X hX => prod_congr rfl fun a ha => h a ?_
  exact mem_powerset.mp (mem_filter.mp hX).1 ha

omit [DecidableEq P] in
lemma gas_le_gas {K' : P → ℝ} {S : Finset P} (hK : ∀ a ∈ S, 0 ≤ K a) (h : ∀ a ∈ S, K a ≤ K' a) :
    gas R K S ≤ gas R K' S := by
  classical
  refine sum_le_sum fun X hX => prod_le_prod₀ ?_ ?_ <;>
  · intro a ha
    have := mem_powerset.mp (mem_filter.mp hX).1 ha
    first | exact hK a this | exact h a this

end gas

/-! ### Lemma 12.4 -/

/-- **Lemma 12.4** (in the form in which it is used: the factor `e^{-a|W∖∪D|}` is written as
`e^{-a|W|} ∏ e^{a|D|}`). -/
theorem cover {V : Type*} [DecidableEq V] {a : ℝ} (𝒟 : Finset (Finset V))
    (hne : ∀ D ∈ 𝒟, D.Nonempty) (ϖ : Finset V → ℝ) (h0 : ∀ D, 0 ≤ ϖ D)
    (h : ∀ q, ∑ D ∈ 𝒟 with q ∈ D, ϖ D ≤ 1 - Real.exp (-a)) (W : Finset V) :
    gas Disjoint (fun D => ϖ D * Real.exp (a * D.card)) (𝒟.filter (· ⊆ W)) ≤
      Real.exp (a * W.card) := by
  classical
  have hK : ∀ D : Finset V, 0 ≤ ϖ D * Real.exp (a * D.card) := fun D =>
    mul_nonneg (h0 D) (Real.exp_pos _).le
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    subst hn
    rcases W.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · have h1 : 𝒟.filter (· ⊆ (∅ : Finset V)) = ∅ := by
        refine filter_false_of_mem fun D hD hD' => ?_
        exact (hne D hD).ne_empty (subset_empty.mp hD')
      rw [h1, gas_empty]
      simp
    · have h1 : 𝒟.filter (· ⊆ W) = 𝒟.filter (· ⊆ W.erase q) ∪
          (𝒟.filter (· ⊆ W)).filter (q ∈ ·) := by
        ext D
        simp only [mem_filter, mem_union, subset_erase]
        tauto
      have h2 : gas Disjoint (fun D => ϖ D * Real.exp (a * D.card)) (𝒟.filter (· ⊆ W)) ≤
          gas Disjoint (fun D => ϖ D * Real.exp (a * D.card)) (𝒟.filter (· ⊆ W.erase q)) +
          ∑ D ∈ (𝒟.filter (· ⊆ W)).filter (q ∈ ·), ϖ D * Real.exp (a * D.card) *
            gas Disjoint (fun D => ϖ D * Real.exp (a * D.card))
              ((𝒟.filter (· ⊆ W)).filter (Disjoint D)) := by
        have := gas_union_le (R := Disjoint) (K := fun D : Finset V => ϖ D * Real.exp (a * D.card))
          (fun _ _ h => h.symm) hK (𝒟.filter (· ⊆ W.erase q)) ((𝒟.filter (· ⊆ W)).filter (q ∈ ·))
        rw [← h1] at this
        convert this using 6
      refine h2.trans ?_
      have hc : ((W.erase q).card : ℝ) = W.card - 1 := by
        rw [card_erase_of_mem hq, Nat.cast_sub (card_pos.mpr ⟨q, hq⟩)]
        simp
      have h3 := ih _ (card_erase_lt_of_mem hq) (W.erase q) rfl
      have h4 : ∀ D ∈ (𝒟.filter (· ⊆ W)).filter (q ∈ ·), ϖ D * Real.exp (a * D.card) *
          gas Disjoint (fun D => ϖ D * Real.exp (a * D.card))
            ((𝒟.filter (· ⊆ W)).filter (Disjoint D)) ≤ ϖ D * Real.exp (a * W.card) := by
        intro D hD
        simp only [mem_filter] at hD
        have h5 : (𝒟.filter (· ⊆ W)).filter (Disjoint D) = 𝒟.filter (· ⊆ W \ D) := by
          ext D'
          simp only [mem_filter, subset_sdiff, and_assoc, disjoint_comm]
        have h6 : (W \ D).card < W.card := by
          refine card_lt_card ⟨sdiff_subset, fun hs => ?_⟩
          exact (mem_sdiff.mp (hs hq)).2 hD.2
        have h7 := ih _ h6 (W \ D) rfl
        rw [h5]
        calc _ ≤ ϖ D * Real.exp (a * D.card) * Real.exp (a * (W \ D).card) :=
              mul_le_mul_of_nonneg_left h7 (hK D)
          _ = _ := by
            rw [mul_assoc, ← Real.exp_add, ← mul_add, card_sdiff_of_subset hD.1.2,
              Nat.cast_sub (card_le_card hD.1.2)]
            ring_nf
      have h5 : ∑ D ∈ (𝒟.filter (· ⊆ W)).filter (q ∈ ·), ϖ D ≤ 1 - Real.exp (-a) := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun D _ _ => h0 D) (h q)
        exact filter_subset_filter _ (filter_subset _ _)
      calc _ ≤ Real.exp (a * (W.erase q).card) +
            ∑ D ∈ (𝒟.filter (· ⊆ W)).filter (q ∈ ·), ϖ D * Real.exp (a * W.card) :=
            add_le_add h3 (sum_le_sum h4)
        _ ≤ Real.exp (a * (W.erase q).card) + (1 - Real.exp (-a)) * Real.exp (a * W.card) := by
            rw [← sum_mul]
            gcongr
        _ = Real.exp (a * W.card) := by
            have : Real.exp (a * (W.erase q).card) = Real.exp (-a) * Real.exp (a * W.card) := by
              rw [hc, ← Real.exp_add]; ring_nf
            rw [this]; ring

/-! ### Finner's inequality -/

section finner

/-- One coordinate. -/
lemma finner_one {ι : Type*} (X : Finset ι) {k : ℕ} (hk : 0 < k) (hX : k ≤ X.card)
    (a b : ι → ℝ) (ha : ∀ x ∈ X, 0 ≤ a x) (hb : ∀ x ∈ X, 0 ≤ b x) :
    ∏ x ∈ X, a x ^ (1 / k : ℝ) + ∏ x ∈ X, b x ^ (1 / k : ℝ) ≤ ∏ x ∈ X, (a x + b x) ^ (1 / k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) < 1 / k := by positivity
  by_cases h0 : ∃ x ∈ X, a x + b x = 0
  · obtain ⟨x, hx, h⟩ := h0
    have h1 : a x = 0 := by linarith [ha x hx, hb x hx]
    have h2 : b x = 0 := by linarith [ha x hx, hb x hx]
    rw [prod_eq_zero hx (by rw [h1, Real.zero_rpow hp.ne']),
      prod_eq_zero hx (by rw [h2, Real.zero_rpow hp.ne']), add_zero]
    exact prod_nonneg fun x hx => Real.rpow_nonneg (add_nonneg (ha x hx) (hb x hx)) _
  push Not at h0
  have hs : ∀ x ∈ X, 0 < a x + b x := fun x hx =>
    lt_of_le_of_ne (add_nonneg (ha x hx) (hb x hx)) (h0 x hx).symm
  have hcard : (0 : ℝ) < X.card := by exact_mod_cast hk.trans_le hX
  -- the normalized functions
  have key : ∀ c : ι → ℝ, (∀ x ∈ X, 0 ≤ c x) → (∀ x ∈ X, c x ≤ a x + b x) →
      ∏ x ∈ X, c x ^ (1 / k : ℝ) ≤ (∏ x ∈ X, (a x + b x) ^ (1 / k : ℝ)) *
        ∑ x ∈ X, (1 / X.card : ℝ) * (c x / (a x + b x)) := by
    intro c hc hcs
    have h1 : ∀ x ∈ X, c x ^ (1 / k : ℝ) ≤
        (a x + b x) ^ (1 / k : ℝ) * (c x / (a x + b x)) ^ (1 / X.card : ℝ) := by
      intro x hx
      have h2 : c x = (a x + b x) * (c x / (a x + b x)) := by field_simp [(hs x hx).ne']
      have h3 : 0 ≤ c x / (a x + b x) := div_nonneg (hc x hx) (hs x hx).le
      have h4 : c x / (a x + b x) ≤ 1 := (div_le_one (hs x hx)).mpr (hcs x hx)
      calc c x ^ (1 / k : ℝ) = (a x + b x) ^ (1 / k : ℝ) * (c x / (a x + b x)) ^ (1 / k : ℝ) := by
            rw [← Real.mul_rpow (hs x hx).le h3, ← h2]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hs x hx).le _)
            refine Real.rpow_le_rpow_of_exponent_ge' h3 h4 (by positivity) ?_
            exact one_div_le_one_div_of_le hk' (by exact_mod_cast hX)
    refine (prod_le_prod₀ (fun x hx => Real.rpow_nonneg (hc x hx) _) h1).trans ?_
    rw [prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun x hx => Real.rpow_nonneg (hs x hx).le _)
    refine Real.geom_mean_le_arith_mean_weighted X (fun _ => 1 / X.card) _ (fun _ _ => by positivity)
      ?_ fun x hx => div_nonneg (hc x hx) (hs x hx).le
    rw [sum_const, nsmul_eq_mul]
    field_simp
  have h1 := key a ha fun x hx => by linarith [hb x hx]
  have h2 := key b hb fun x hx => by linarith [ha x hx]
  have h3 : ∑ x ∈ X, (1 / X.card : ℝ) * (a x / (a x + b x)) +
      ∑ x ∈ X, (1 / X.card : ℝ) * (b x / (a x + b x)) = 1 := by
    rw [← sum_add_distrib]
    have : ∀ x ∈ X, (1 / X.card : ℝ) * (a x / (a x + b x)) + (1 / X.card : ℝ) * (b x / (a x + b x)) =
        1 / X.card := by
      intro x hx
      rw [← mul_add, ← add_div, div_self (hs x hx).ne', mul_one]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    field_simp
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [← mul_add, h3, mul_one]

variable {P ι : Type*} [DecidableEq P]

/-- **Finner's inequality** for sums over subsets: if every element of `S` belongs to at least `k`
of the sets `I x`, then `∑_{Y ⊆ S} ∏_x g_x(Y ∩ I_x)^{1/k} ≤ ∏_x (∑_{Y ⊆ I_x ∩ S} g_x(Y))^{1/k}`. -/
theorem finner (X : Finset ι) {k : ℕ} (hk : 0 < k) (I : ι → Finset P) (g : ι → Finset P → ℝ)
    (hg : ∀ x Y, 0 ≤ g x Y) (S : Finset P) (hS : ∀ p ∈ S, k ≤ (X.filter fun x => p ∈ I x).card) :
    ∑ Y ∈ S.powerset, ∏ x ∈ X, g x (Y ∩ I x) ^ (1 / k : ℝ) ≤
      ∏ x ∈ X, (∑ Y ∈ (S ∩ I x).powerset, g x Y) ^ (1 / k : ℝ) := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | @insert p S hp ih =>
    have hS' : ∀ p ∈ S, k ≤ (X.filter fun x => p ∈ I x).card := fun q hq =>
      hS q (mem_insert_of_mem hq)
    have hinj : Set.InjOn (insert p) (S.powerset : Set (Finset P)) := by
      intro Y hY Z hZ hYZ
      have h1 : p ∉ Y := fun h => hp (mem_powerset.mp hY h)
      have h2 : p ∉ Z := fun h => hp (mem_powerset.mp hZ h)
      rw [← erase_insert h1, ← erase_insert h2]
      exact congrArg (fun W => erase W p) hYZ
    -- the functions after summation over the coordinate `p`
    set X1 := X.filter fun x => p ∈ I x with hX1
    set X0 := X.filter fun x => p ∉ I x with hX0
    let g' : ι → Finset P → ℝ := fun x Y => if p ∈ I x then g x Y + g x (insert p Y) else g x Y
    have hg' : ∀ x Y, 0 ≤ g' x Y := by
      intro x Y
      by_cases h : p ∈ I x
      · simp only [g', h, ite_true]; exact add_nonneg (hg _ _) (hg _ _)
      · simp only [g', h, ite_false]; exact hg _ _
    have hsplit : ∀ f : ι → ℝ, ∏ x ∈ X, f x = (∏ x ∈ X1, f x) * ∏ x ∈ X0, f x := fun f =>
      (prod_filter_mul_prod_filter_not X (fun x => p ∈ I x) f).symm
    have h1 : ∑ Y ∈ (insert p S).powerset, ∏ x ∈ X, g x (Y ∩ I x) ^ (1 / k : ℝ) ≤
        ∑ Y ∈ S.powerset, ∏ x ∈ X, g' x (Y ∩ I x) ^ (1 / k : ℝ) := by
      rw [powerset_insert, sum_union, sum_image hinj, ← sum_add_distrib]
      · refine sum_le_sum fun Y hY => ?_
        have hpY : p ∉ Y := fun h => hp (mem_powerset.mp hY h)
        rw [hsplit, hsplit, hsplit]
        have e0 : ∏ x ∈ X0, g x (insert p Y ∩ I x) ^ (1 / k : ℝ) =
            ∏ x ∈ X0, g x (Y ∩ I x) ^ (1 / k : ℝ) :=
          prod_congr rfl fun x hx => by rw [insert_inter_of_notMem (mem_filter.mp hx).2]
        have e1 : ∏ x ∈ X0, g' x (Y ∩ I x) ^ (1 / k : ℝ) =
            ∏ x ∈ X0, g x (Y ∩ I x) ^ (1 / k : ℝ) :=
          prod_congr rfl fun x hx => by simp only [g', (mem_filter.mp hx).2, ite_false]
        have e2 : ∏ x ∈ X1, g x (insert p Y ∩ I x) ^ (1 / k : ℝ) =
            ∏ x ∈ X1, g x (insert p (Y ∩ I x)) ^ (1 / k : ℝ) :=
          prod_congr rfl fun x hx => by rw [insert_inter_of_mem (mem_filter.mp hx).2]
        have e3 : ∏ x ∈ X1, g' x (Y ∩ I x) ^ (1 / k : ℝ) =
            ∏ x ∈ X1, (g x (Y ∩ I x) + g x (insert p (Y ∩ I x))) ^ (1 / k : ℝ) :=
          prod_congr rfl fun x hx => by simp only [g', (mem_filter.mp hx).2, ite_true]
        rw [e0, e1, e2, e3, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_
          (prod_nonneg fun x _ => Real.rpow_nonneg (hg _ _) _)
        exact finner_one X1 hk (hS p (mem_insert_self _ _)) _ _ (fun _ _ => hg _ _)
          fun _ _ => hg _ _
      · rw [disjoint_left]
        intro Y hY hY'
        obtain ⟨Z, _, rfl⟩ := mem_image.mp hY'
        exact hp (mem_powerset.mp hY (mem_insert_self _ _))
    refine (h1.trans (ih g' hg' hS')).trans (le_of_eq ?_)
    refine prod_congr rfl fun x _ => ?_
    congr 1
    by_cases h : p ∈ I x
    · rw [insert_inter_of_mem h, powerset_insert, sum_union, sum_image, ← sum_add_distrib]
      · exact sum_congr rfl fun Y _ => by simp only [g', h, ite_true]
      · intro Y hY Z hZ hYZ
        exact hinj (powerset_mono.mpr inter_subset_left hY) (powerset_mono.mpr inter_subset_left hZ) hYZ
      · rw [disjoint_left]
        intro Y hY hY'
        obtain ⟨Z, _, rfl⟩ := mem_image.mp hY'
        exact hp (mem_inter.mp (mem_powerset.mp hY (mem_insert_self _ _))).1
    · rw [insert_inter_of_notMem h]
      exact sum_congr rfl fun Y _ => by simp only [g', h, ite_false]

end finner

end LJ.Low
