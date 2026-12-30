import LJLow.SolidLimit

/-!
# Truncated solid ensembles

`V` is a given translation invariant hole weight.  `Ut β l V n` are the truncated hole weights
(the truncation is by the number of sites instead of the diameter), `Us` their limit and `ps` the
limit of the numbers `p_n = pU (Ut n)`.  The main results are `Us_lower` (`(A_l)` for `l → ∞`),
`Us_peierls` (`(P_l)`), `ps_le`, `le_ps` (`(L_l)`), and `ps_cap`.
-/

namespace LJ.Low

open Finset Filter
open SimpleGraph (Reachable Adj)

variable {β l : ℝ} {V : Finset Site → ℝ}

/-- The truncated hole weights. -/
noncomputable def Ut (β l : ℝ) (V : Finset Site → ℝ) : ℕ → Finset Site → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun H => if H.card = n + 1 then
      min (V H) (Real.exp (pU β l (Ut β l V n) * H.card + β / 8 * bd (H : Set Site)))
      else Ut β l V n H

lemma Ut_succ_eq {n : ℕ} {H : Finset Site} (h : H.card = n + 1) : Ut β l V (n + 1) H =
    min (V H) (Real.exp (pU β l (Ut β l V n) * H.card + β / 8 * bd (H : Set Site))) := by
  rw [Ut]; exact ite_eq_left h

lemma Ut_succ_ne {n : ℕ} {H : Finset Site} (h : H.card ≠ n + 1) :
    Ut β l V (n + 1) H = Ut β l V n H := by
  conv_lhs => rw [Ut]
  exact ite_eq_right h

lemma Ut_big {n : ℕ} {H : Finset Site} (h : n < H.card) : Ut β l V n H = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ut_succ_ne (by omega), ih (by omega)]

lemma Ut_nonneg (hV : ∀ H, 0 ≤ V H) (n : ℕ) (H : Finset Site) : 0 ≤ Ut β l V n H := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases h : H.card = n + 1
    · rw [Ut_succ_eq h]; exact le_min (hV H) (Real.exp_pos _).le
    · rw [Ut_succ_ne h]; exact ih

lemma Ut_tr (hV : ∀ x H, V (tr x H) = V H) (n : ℕ) (x : Site) (H : Finset Site) :
    Ut β l V n (tr x H) = Ut β l V n H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : H.card = n + 1
    · rw [Ut_succ_eq h, Ut_succ_eq (by rw [card_tr]; exact h), hV, card_tr, bd_tr]
    · rw [Ut_succ_ne h, Ut_succ_ne (by rw [card_tr]; exact h), ih]

lemma Ut_step (hV : ∀ H, 0 ≤ V H) (n : ℕ) (H : Finset Site) :
    Ut β l V n H ≤ Ut β l V (n + 1) H := by
  by_cases h : H.card = n + 1
  · rw [Ut_big (by omega)]; exact Ut_nonneg hV _ _
  · rw [Ut_succ_ne h]

lemma Ut_mono (hV : ∀ H, 0 ≤ V H) {n m : ℕ} (h : n ≤ m) (H : Finset Site) :
    Ut β l V n H ≤ Ut β l V m H := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (Ut_step hV m H)

/-- The limit of the truncated hole weights. -/
noncomputable def Us (β l : ℝ) (V : Finset Site → ℝ) (H : Finset Site) : ℝ := Ut β l V H.card H

lemma Ut_eq_Us {n : ℕ} {H : Finset Site} (h : H.card ≤ n) : Ut β l V n H = Us β l V H := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Ut_succ_ne (by omega), ih]

lemma Ut_le_Us (hV : ∀ H, 0 ≤ V H) (n : ℕ) (H : Finset Site) : Ut β l V n H ≤ Us β l V H := by
  rcases le_or_gt H.card n with h | h
  · rw [Ut_eq_Us h]
  · rw [Ut_big h]; exact Ut_nonneg hV _ _

lemma Us_nonneg (hV : ∀ H, 0 ≤ V H) (H : Finset Site) : 0 ≤ Us β l V H := Ut_nonneg hV _ _

lemma Us_tr (hV : ∀ x H, V (tr x H) = V H) (x : Site) (H : Finset Site) :
    Us β l V (tr x H) = Us β l V H := by
  rw [Us, Us, card_tr, Ut_tr hV]

lemma Us_le (hV : ∀ H, 0 ≤ V H) (H : Finset Site) : Us β l V H ≤ V H := by
  rw [Us]
  rcases Nat.eq_zero_or_eq_succ_pred H.card with h | h
  · rw [h]; exact hV H
  · rw [h, Ut_succ_eq h]; exact min_le_left _ _

/-! ### Changing hole weights -/

/-- `S_U(E)` depends only on the weights of the possible holes. -/
lemma SS_congr {U U' : Finset Site → ℝ} {E : Finset Site}
    (h : ∀ C, IsSol E C → ∀ H ∈ scs (E \ C), U H = U' H) : SS β l U E = SS β l U' E :=
  sum_congr rfl fun C hC => by rw [prod_congr rfl (h C (mem_Sol.mp hC))]

lemma SS_Us (E : Finset Site) {n : ℕ} (h : E.card ≤ n) :
    SS β l (Ut β l V n) E = SS β l (Us β l V) E :=
  SS_congr fun _ _ _ hH => Ut_eq_Us
    (((card_le_card (scs_subset hH)).trans (card_le_card sdiff_subset)).trans h)

/-- The sum over the holes in a box. -/
lemma sum_holesQ_le {M k₀ : ℕ} (F : Finset (Finset Site)) (hF : ∀ H ∈ F, H ⊆ box M ∧ InH H ∧
    k₀ ≤ bd (H : Set Site)) {t : ℝ} (ht : 3 ≤ t) :
    ∑ H ∈ F, Real.exp (-t * bd (H : Set Site)) ≤ (M : ℝ) ^ 2 * (2 * Real.exp (-(t - 2) * k₀)) := by
  classical
  have h1 : F ⊆ (box M).biUnion fun y => F.filter fun H => y ∈ H := by
    intro H hH
    obtain ⟨y, hy⟩ := (hF H hH).2.1.1
    exact mem_biUnion.mpr ⟨y, (hF H hH).1 hy, mem_filter.mpr ⟨hH, hy⟩⟩
  calc _ ≤ ∑ H ∈ (box M).biUnion fun y => F.filter fun H => y ∈ H, Real.exp (-t * bd (H : Set Site)) :=
        sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => (Real.exp_pos _).le
    _ ≤ ∑ y ∈ box M, ∑ H ∈ F with y ∈ H, Real.exp (-t * bd (H : Set Site)) :=
        sum_biUnion_le_sum_sum _ _ _ fun _ => (Real.exp_pos _).le
    _ ≤ ∑ y ∈ box M, 2 * Real.exp (-(t - 2) * k₀) := by
        refine sum_le_sum fun y _ => sum_exp_inH y _ k₀ (fun H hH => ?_) ht
        obtain ⟨h2, h3⟩ := mem_filter.mp hH
        exact ⟨(hF H h2).2.1, h3, (hF H h2).2.2⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_box]; push_cast; ring

/-! ### The induction -/

/-- The condition which gives the Peierls estimate. -/
def Fills (β l : ℝ) (U : Finset Site → ℝ) : Prop :=
  ∀ H : Finset Site, U H ≤ Real.exp (-(β / 3) * bd (H : Set Site)) *
    (SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site)))

/-- The upper bound for hole weights. -/
def Capped (β l : ℝ) (U : Finset Site → ℝ) : Prop :=
  ∀ H : Finset Site, U H ≤ Real.exp ((l + 1) * H.card + β / 2 * bd (H : Set Site))

lemma Fills.peierls {U : Finset Site → ℝ} (h : Fills β l U) (hU : ∀ H, 0 ≤ U H) {E : Finset Site}
    (hE : PConn (E : Set Site)) (hne : E.Nonempty) (H : Finset Site) :
    U H * holeSum β l U E H ≤ Real.exp (-(β / 3) * bd (H : Set Site)) * SS β l U E := by
  have h1 := holeSum_mul_le (β := β) (l := l) hU hE hne H
  have h2 := holeSum_nonneg (β := β) (l := l) hU E H
  calc _ ≤ Real.exp (-(β / 3) * bd (H : Set Site)) *
        (SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site))) * holeSum β l U E H :=
        mul_le_mul_of_nonneg_right (h H) h2
    _ = Real.exp (-(β / 3) * bd (H : Set Site)) * (holeSum β l U E H *
        (SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

lemma Fills.lower {U : Finset Site → ℝ} (hβ : 200 ≤ β) (h : Fills β l U) (hU : ∀ H, 0 ≤ U H)
    (hUt : ∀ x H, U (tr x H) = U H) (hUle : Capped β l U) (E : Finset Site) :
    pU β l U * E.card - (β / 2 + 5) * bd (E : Set Site) ≤ Real.log (SS β l U E) := by
  refine lower_all hU (fun E hne hE => ?_) E
  refine solid_lower (t := β / 3) (by linarith) hU hUt hUle (by linarith) (fun M hM H => ?_)
    (fun δ hδ => pU_frequently (by linarith) hU hδ) hne hE
  exact h.peierls hU (box_pconn M) ⟨_, (box_min hM).1⟩ H

/-- The estimate (14.7): a hole weight below the cap is small compared with the filled hole. -/
lemma cap_le {U : Finset Site → ℝ} (hβ : 200 ≤ β) (h : Fills β l U) (hU : ∀ H, 0 ≤ U H)
    (hUt : ∀ x H, U (tr x H) = U H) (hUle : Capped β l U) (H : Finset Site) :
    Real.exp (pU β l U * H.card + β / 8 * bd (H : Set Site)) ≤
      Real.exp (-(β / 3) * bd (H : Set Site)) *
        (SS β l U H * Real.exp ((β - Real.log 4) * bd (H : Set Site))) := by
  have h1 := h.lower hβ hU hUt hUle H
  have h2 : Real.exp (pU β l U * H.card - (β / 2 + 5) * bd (H : Set Site)) ≤ SS β l U H := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (SS_pos hU H), Real.log_exp]; exact h1
  calc _ ≤ Real.exp (-(β / 3) * bd (H : Set Site)) *
        (Real.exp (pU β l U * H.card - (β / 2 + 5) * bd (H : Set Site)) *
          Real.exp ((β - Real.log 4) * bd (H : Set Site))) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h3 := log_four_le
        have h4 : (0 : ℝ) ≤ bd (H : Set Site) := Nat.cast_nonneg _
        nlinarith
    _ ≤ _ := by gcongr

open Classical in
/-- The holes in the box with more than `n` and at most `N` sites. -/
noncomputable def hQ (M n N : ℕ) : Finset (Finset Site) :=
  (holesQ M).filter fun H => n < H.card ∧ H.card ≤ N

lemma hQ_split (M : ℕ) {n N : ℕ} (h : n ≤ N) :
    ∑ H ∈ hQ M n (N + 1), Real.exp (-(β / 3) * bd (H : Set Site)) =
      ∑ H ∈ hQ M n N, Real.exp (-(β / 3) * bd (H : Set Site)) +
        ∑ H ∈ hQ M N (N + 1), Real.exp (-(β / 3) * bd (H : Set Site)) := by
  classical
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [hQ, mem_union, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_ge N H.card with h4 | h4
      · exact Or.inr ⟨h1, h4, h3⟩
      · exact Or.inl ⟨h1, h2, h4⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨h1, by omega, h3⟩
  · rw [disjoint_left]
    intro H h1 h2
    have h3 := (mem_filter.mp h1).2.2
    have h4 := (mem_filter.mp h2).2.1
    omega

/-- One step of the induction: the increment. -/
lemma incr (hβ : 200 ≤ β) (hV : ∀ H, 0 ≤ V H) (hVt : ∀ x H, V (tr x H) = V H) {n : ℕ}
    (h1 : Fills β l (Ut β l V n)) (h2 : Capped β l (Ut β l V n)) {M : ℕ} (hM : 1 ≤ M) :
    SS β l (Ut β l V (n + 1)) (box M) ≤ SS β l (Ut β l V n) (box M) *
      Real.exp (∑ H ∈ hQ M n (n + 1), Real.exp (-(β / 3) * bd (H : Set Site))) := by
  classical
  have hU := Ut_nonneg (β := β) (l := l) hV n
  have hQne : (box M).Nonempty := ⟨_, (box_min hM).1⟩
  have hcard : ∀ H ∈ hQ M n (n + 1), H.card = n + 1 := by
    intro H hH
    have := (mem_filter.mp hH).2
    omega
  have h3 := SS_extend (β := β) (l := l) hU (V := Ut β l V (n + 1))
    (r := fun H => Real.exp (-(β / 3) * bd (H : Set Site))) (Ut_nonneg hV (n + 1))
    (fun _ => (Real.exp_pos _).le) (box_pconn M) hQne (hQ M n (n + 1))
    (fun H _ => Ut_step hV n H) (fun H hH => by
      rw [Ut_succ_eq (hcard H hH)]
      exact (min_le_right _ _).trans (cap_le hβ h1 hU (Ut_tr hVt n) h2 H))
  refine le_trans (le_of_eq (SS_congr fun C hC H hH => ?_)) h3
  have h4 : H ∈ holesQ M := mem_holesQ.mpr ⟨(hC.hole_disjoint_rim hH).1,
    hC.inH (box_pconn M) (hC.nonempty hQne) hH⟩
  by_cases h5 : H.card = n + 1
  · exact (ite_eq_left (mem_filter.mpr ⟨h4, by omega, by omega⟩)).symm
  · rw [ite_eq_right fun h => h5 (hcard H h), Ut_succ_ne h5]

lemma SS_zero (E : Finset Site) : SS β l (Ut β l V 0) E = wz β l E := by
  rw [SS, sum_eq_single_of_mem _ (mem_Sol.mpr (isSol_self E))]
  · have h0 : scs (E \ E) = ∅ := by rw [sdiff_self]; exact image_empty _
    rw [h0, prod_empty, mul_one]
  · intro C hC hne
    have h2 : (E \ C).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hne (Subset.antisymm (mem_Sol.mp hC).sub h)
    obtain ⟨x, hx⟩ := h2
    obtain ⟨H, hH, _⟩ := exists_scs hx
    rw [prod_eq_zero hH rfl, mul_zero]

lemma SS_box_zero (hβ : 0 ≤ β) (M : ℕ) : SS β l (Ut β l V 0) (box M) ≤ Real.exp (l * (M : ℝ) ^ 2) := by
  rw [SS_zero]
  refine (wz_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [card_box]
  have : 0 ≤ β / 2 * bd (box M : Set Site) := by positivity
  push_cast
  linarith

lemma small_exp {t : ℝ} (ht : 200 ≤ t) : 2 * Real.exp (-(t / 3 - 2) * (4 : ℕ)) ≤ Real.exp (-(t / 3)) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (-(t / 3 - 2) * (4 : ℕ)) ≤ Real.exp 1 * Real.exp (-(t / 3 - 2) * (4 : ℕ)) := by
        gcongr
    _ = Real.exp (1 + -(t / 3 - 2) * (4 : ℕ)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)

lemma exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 := by
  rw [Real.exp_le_one_iff]; linarith

/-- The induction. -/
theorem Ut_main (hβ : 200 ≤ β) (hV : ∀ H, 0 ≤ V H) (hVt : ∀ x H, V (tr x H) = V H) (n : ℕ) :
    Fills β l (Ut β l V n) ∧ Capped β l (Ut β l V n) ∧
      (∀ M : ℕ, 1 ≤ M → SS β l (Ut β l V n) (box M) ≤ Real.exp (l * (M : ℝ) ^ 2) *
        Real.exp (∑ H ∈ hQ M 0 n, Real.exp (-(β / 3) * bd (H : Set Site)))) ∧
      pU β l (Ut β l V n) ≤ l + Real.exp (-(β / 3)) := by
  classical
  have hβ0 : 0 ≤ β := by linarith
  have hp : ∀ n, (∀ M : ℕ, 1 ≤ M → SS β l (Ut β l V n) (box M) ≤ Real.exp (l * (M : ℝ) ^ 2) *
        Real.exp (∑ H ∈ hQ M 0 n, Real.exp (-(β / 3) * bd (H : Set Site)))) →
      pU β l (Ut β l V n) ≤ l + Real.exp (-(β / 3)) := by
    intro n h
    refine pU_le hβ0 (Ut_nonneg hV n) ((eventually_ge_atTop 1).mono fun M hM => ?_)
    have h0 : (0 : ℝ) < (M : ℝ) ^ 2 := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      positivity
    rw [fU, div_le_iff₀ h0]
    have h1 := Real.log_le_log (SS_pos (Ut_nonneg hV n) (box M)) (h M hM)
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
    have h2 := sum_holesQ_le (M := M) (k₀ := 4) (hQ M 0 n) (fun H hH => by
      obtain ⟨h3, h4⟩ := mem_holesQ.mp (mem_filter.mp hH).1
      exact ⟨h3, h4, four_le_bd H.finite_toSet (coe_nonempty.mpr h4.1)⟩) (t := β / 3) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (small_exp hβ) h0.le
    linarith
  induction n with
  | zero =>
    have h3 : ∀ M : ℕ, 1 ≤ M → SS β l (Ut β l V 0) (box M) ≤ Real.exp (l * (M : ℝ) ^ 2) *
        Real.exp (∑ H ∈ hQ M 0 0, Real.exp (-(β / 3) * bd (H : Set Site))) := by
      intro M _
      refine (SS_box_zero hβ0 M).trans (le_mul_of_one_le_right (Real.exp_pos _).le ?_)
      exact Real.one_le_exp (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    refine ⟨fun H => ?_, fun H => (Real.exp_pos _).le, h3, hp 0 h3⟩
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (SS_nonneg (Ut_nonneg hV 0) H)
      (Real.exp_pos _).le)
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have h3' : ∀ M : ℕ, 1 ≤ M → SS β l (Ut β l V (n + 1)) (box M) ≤ Real.exp (l * (M : ℝ) ^ 2) *
        Real.exp (∑ H ∈ hQ M 0 (n + 1), Real.exp (-(β / 3) * bd (H : Set Site))) := by
      intro M hM
      refine (incr hβ hV hVt h1 h2 hM).trans ?_
      rw [hQ_split M (Nat.zero_le n), Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h3 M hM) (Real.exp_pos _).le
    refine ⟨fun H => ?_, fun H => ?_, h3', hp _ h3'⟩
    · have h5 : SS β l (Ut β l V n) H ≤ SS β l (Ut β l V (n + 1)) H :=
        SS_mono (Ut_nonneg hV n) (Ut_step hV n) H
      by_cases h : H.card = n + 1
      · rw [Ut_succ_eq h]
        refine ((min_le_right _ _).trans (cap_le hβ h1 (Ut_nonneg hV n) (Ut_tr hVt n) h2 H)).trans ?_
        gcongr
      · rw [Ut_succ_ne h]
        refine (h1 H).trans ?_
        gcongr
    · by_cases h : H.card = n + 1
      · rw [Ut_succ_eq h]
        refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
        have h5 : Real.exp (-(β / 3)) ≤ 1 := exp_neg_le_one (by linarith)
        have h6 : pU β l (Ut β l V n) ≤ l + 1 := by linarith
        have h7 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
        have h8 : (0 : ℝ) ≤ bd (H : Set Site) := Nat.cast_nonneg _
        nlinarith
      · rw [Ut_succ_ne h]; exact h2 H

/-! ### The limit `n → ∞` -/

/-- `p_* = lim p_n`. -/
noncomputable def ps (β l : ℝ) (V : Finset Site → ℝ) : ℝ := ⨆ n, pU β l (Ut β l V n)

section limit

variable (hβ : 200 ≤ β) (hV : ∀ H, 0 ≤ V H) (hVt : ∀ x H, V (tr x H) = V H)
include hβ hV hVt

lemma ps_bdd : BddAbove (Set.range fun n => pU β l (Ut β l V n)) :=
  ⟨l + Real.exp (-(β / 3)), by rintro _ ⟨n, rfl⟩; exact (Ut_main hβ hV hVt n).2.2.2⟩

lemma pU_le_ps (n : ℕ) : pU β l (Ut β l V n) ≤ ps β l V := le_ciSup (ps_bdd hβ hV hVt) n

/-- `(L_l)`, the upper bound. -/
lemma ps_le : ps β l V ≤ l + Real.exp (-(β / 3)) :=
  ciSup_le fun n => (Ut_main hβ hV hVt n).2.2.2

lemma le_ps : l - hst ≤ ps β l V :=
  (le_pU_self (by linarith) (Ut_nonneg hV 0) (Ut_main hβ hV hVt 0).2.1).trans
    (pU_le_ps hβ hV hVt 0)

/-- `(A_l)` in the limit. -/
theorem Us_lower (E : Finset Site) :
    ps β l V * E.card - (β / 2 + 5) * bd (E : Set Site) ≤ Real.log (SS β l (Us β l V) E) := by
  have h1 : ∀ n, pU β l (Ut β l V n) * E.card ≤
      Real.log (SS β l (Us β l V) E) + (β / 2 + 5) * bd (E : Set Site) := by
    intro n
    have h2 := (Ut_main (l := l) hβ hV hVt n).1.lower hβ (Ut_nonneg hV n) (Ut_tr hVt n)
      (Ut_main hβ hV hVt n).2.1 E
    have h3 := Real.log_le_log (SS_pos (β := β) (l := l) (Ut_nonneg (β := β) (l := l) hV n) E)
      (SS_mono (β := β) (l := l) (Ut_nonneg hV n) (Ut_le_Us hV n) E)
    linarith
  have h2 : ps β l V * E.card ≤ Real.log (SS β l (Us β l V) E) + (β / 2 + 5) * bd (E : Set Site) := by
    rcases (Nat.cast_nonneg E.card : (0 : ℝ) ≤ E.card).eq_or_lt with h | h
    · have := h1 0
      rw [← h] at this ⊢
      simpa using this
    · rw [← le_div_iff₀ h]
      exact ciSup_le fun n => (le_div_iff₀ h).mpr (h1 n)
  linarith

lemma Us_fills : Fills β l (Us β l V) := by
  intro H
  have h1 := (Ut_main (l := l) hβ hV hVt H.card).1 H
  rwa [SS_Us H le_rfl] at h1

/-- `(P_l)` in the limit, for one hole. -/
theorem Us_peierls {E : Finset Site} (hE : PConn (E : Set Site)) (hne : E.Nonempty)
    (H : Finset Site) : Us β l V H * holeSum β l (Us β l V) E H ≤
      Real.exp (-(β / 3) * bd (H : Set Site)) * SS β l (Us β l V) E :=
  (Us_fills hβ hV hVt).peierls (Us_nonneg hV) hE hne H

/-- `(L_l)`, the increments. -/
lemma SS_incr {n N : ℕ} (h : n ≤ N) {M : ℕ} (hM : 1 ≤ M) :
    SS β l (Ut β l V N) (box M) ≤ SS β l (Ut β l V n) (box M) *
      Real.exp (∑ H ∈ hQ M n N, Real.exp (-(β / 3) * bd (H : Set Site))) := by
  induction N, h using Nat.le_induction with
  | base =>
    refine le_mul_of_one_le_right (SS_nonneg (Ut_nonneg hV n) _) ?_
    exact Real.one_le_exp (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  | succ N hN ih =>
    obtain ⟨h1, h2, _, _⟩ := Ut_main (l := l) hβ hV hVt N
    refine (incr hβ hV hVt h1 h2 hM).trans ?_
    rw [hQ_split M hN, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le

lemma fU_incr {n k₀ : ℕ} (hk : ∀ H : Finset Site, n < H.card → k₀ ≤ bd (H : Set Site)) {M : ℕ}
    (hM : 1 ≤ M) : fU β l (Us β l V) M ≤ fU β l (Ut β l V n) M +
      2 * Real.exp (-(β / 3 - 2) * k₀) := by
  have h0 : (0 : ℝ) < (M : ℝ) ^ 2 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  set N := max n (box M).card with hN
  have h1 := SS_incr (l := l) hβ hV hVt (le_max_left n (box M).card) hM
  rw [SS_Us (box M) (le_max_right _ _)] at h1
  have h2 := Real.log_le_log (SS_pos (Us_nonneg hV) (box M)) h1
  rw [Real.log_mul (SS_pos (Ut_nonneg hV n) _).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 := sum_holesQ_le (M := M) (k₀ := k₀) (hQ M n N) (fun H hH => by
    obtain ⟨h3, h4⟩ := mem_holesQ.mp (mem_filter.mp hH).1
    exact ⟨h3, h4, hk H (mem_filter.mp hH).2.1⟩) (t := β / 3) (by linarith)
  rw [fU, fU, div_add' _ _ _ h0.ne', div_le_div_iff_of_pos_right h0]
  linarith

lemma Us_capped : Capped β l (Us β l V) := fun H => (Ut_main hβ hV hVt H.card).2.1 H

lemma ps_le_pU_add {n k₀ : ℕ} (hk : ∀ H : Finset Site, n < H.card → k₀ ≤ bd (H : Set Site)) :
    ps β l V ≤ pU β l (Ut β l V n) + 2 * Real.exp (-(β / 3 - 2) * k₀) := by
  have hβ0 : 0 ≤ β := by linarith
  refine ciSup_le fun N => ?_
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine pU_le hβ0 (Ut_nonneg hV N) ?_
  filter_upwards [pU_eventually hβ0 (Ut_nonneg hV n) (Ut_main (l := l) hβ hV hVt n).2.1 hδ,
    eventually_ge_atTop 1] with M h1 hM
  have h2 := fU_incr (l := l) hβ hV hVt hk hM
  have h3 : fU β l (Ut β l V N) M ≤ fU β l (Us β l V) M := by
    have h4 := Real.log_le_log
      (SS_pos (β := β) (l := l) (Ut_nonneg (β := β) (l := l) hV N) (box M))
      (SS_mono (β := β) (l := l) (Ut_nonneg hV N) (Ut_le_Us hV N) (box M))
    exact div_le_div_of_nonneg_right h4 (by positivity)
  linarith

/-- `(L_l)` in the sharp form `p_* ≤ λ + e^{-β/3}`. -/
lemma ps_le' : ps β l V ≤ l - hst + Real.exp (-(β / 3)) := by
  have hβ0 : 0 ≤ β := by linarith
  have h1 := ps_le_pU_add (l := l) hβ hV hVt (n := 0) (k₀ := 4) fun H hH =>
    four_le_bd H.finite_toSet (coe_nonempty.mpr (card_pos.mp hH))
  have h2 := small_exp hβ
  have h3 : pU β l (Ut β l V 0) ≤ l - hst := by
    refine le_of_forall_pos_le_add fun δ hδ => pU_le hβ0 (Ut_nonneg hV 0) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / δ)
    filter_upwards [eventually_ge_atTop (max N 1)] with M hM
    have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
    have h0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have h4 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    rw [fU, SS_zero, div_le_iff₀ h4, wz, Real.log_div (Real.exp_pos _).ne' (tau_gr_pos _).ne',
      Real.log_exp]
    have h5 := log_tau_ge (box M) ⟨_, (box_min hM1).1⟩ (box_pconn M)
    have h6 : (bd (box M : Set Site) : ℝ) ≤ 4 * M := by exact_mod_cast bd_box_le M
    have h7 : (0 : ℝ) ≤ bd (box M : Set Site) := Nat.cast_nonneg _
    have h8 : (bd (box M : Set Site) : ℝ) * Real.log 4 ≤ 4 * M * 2 :=
      mul_le_mul h6 log_four_le (Real.log_nonneg (by norm_num)) (by positivity)
    have h9 : 8 < M * δ := (div_lt_iff₀ hδ).mp
      (hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hM))
    have h10 : 8 * (M : ℝ) ≤ δ * (M : ℝ) ^ 2 := by nlinarith
    rw [card_box] at h5 ⊢
    push_cast at h5 ⊢
    nlinarith
  linarith

omit hβ hV hVt in
/-- A set with more than `n` sites has at least `4 √n` boundary bonds. -/
lemma exists_k (n : ℕ) : ∃ k₀ : ℕ, (∀ H : Finset Site, n < H.card → k₀ ≤ bd (H : Set Site)) ∧
    16 * (n + 1) ≤ k₀ ^ 2 := by
  classical
  have h : ∃ k : ℕ, 16 * (n + 1) ≤ k ^ 2 := ⟨16 * (n + 1), by nlinarith⟩
  refine ⟨Nat.find h, fun H hH => Nat.find_min' h ?_, Nat.find_spec h⟩
  exact (Nat.mul_le_mul_left 16 hH).trans (card_le_bd H)

/-- The cap in terms of `p_*`. -/
theorem ps_cap {H : Finset Site} (hne : H.Nonempty) (hH : Us β l V H < V H) :
    Real.exp (ps β l V * H.card - 1 + β / 8 * bd (H : Set Site)) < V H := by
  obtain ⟨n, hn⟩ : ∃ n, H.card = n + 1 := ⟨H.card - 1, by have := card_pos.mpr hne; omega⟩
  rw [Us, hn, Ut_succ_eq hn] at hH
  have h1 : Real.exp (pU β l (Ut β l V n) * H.card + β / 8 * bd (H : Set Site)) < V H := by
    rcases min_lt_iff.mp hH with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) h1
  obtain ⟨k₀, h2, h3⟩ := exists_k n
  have h4 := ps_le_pU_add (l := l) hβ hV hVt h2
  have h5 : (16 : ℝ) * H.card ≤ (k₀ : ℝ) ^ 2 := by rw [hn]; exact_mod_cast h3
  have h6 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have h7 := Real.quadratic_le_exp_of_nonneg h6
  have h8 : Real.exp (-(β / 3 - 2) * k₀) ≤ Real.exp (-(k₀ : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h9 : Real.exp (-(k₀ : ℝ)) * Real.exp k₀ = 1 := by rw [← Real.exp_add]; simp
  have h10 : (H.card : ℝ) * (2 * Real.exp (-(k₀ : ℝ))) ≤ 1 := by
    rw [← h9]
    have h11 : (H.card : ℝ) * 2 ≤ Real.exp k₀ := by nlinarith
    have := mul_le_mul_of_nonneg_left h11 (Real.exp_pos (-(k₀ : ℝ))).le
    linarith
  have h11 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  have h12 : ps β l V * H.card ≤ pU β l (Ut β l V n) * H.card + H.card * (2 * Real.exp (-(k₀ : ℝ))) := by
    have h13 : ps β l V ≤ pU β l (Ut β l V n) + 2 * Real.exp (-(k₀ : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_right h13 h11
    linarith
  linarith

/-- The limit of `M⁻² log S_*(Q_M)`. -/
theorem ps_tendsto : Tendsto (fU β l (Us β l V)) atTop (nhds (ps β l V)) := by
  have hβ0 : 0 ≤ β := by linarith
  rw [Metric.tendsto_atTop']
  intro η hη
  -- the upper bound
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∃ k₀ : ℕ, (∀ H : Finset Site, n < H.card → k₀ ≤ bd (H : Set Site)) ∧
      2 * Real.exp (-(β / 3 - 2) * k₀) < η / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((4 / η) ^ 2)
    obtain ⟨k₀, h1, h2⟩ := exists_k n
    refine ⟨n, k₀, h1, ?_⟩
    have h3 : ((4 / η) ^ 2 : ℝ) < (k₀ : ℝ) ^ 2 := by
      have : (16 : ℝ) * (n + 1) ≤ (k₀ : ℝ) ^ 2 := by exact_mod_cast h2
      have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h4 : 4 / η < k₀ := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) h3
    have h5 : Real.exp (-(β / 3 - 2) * k₀) ≤ Real.exp (-(k₀ : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)])
    have h6 : Real.exp (-(k₀ : ℝ)) * Real.exp k₀ = 1 := by rw [← Real.exp_add]; simp
    have h7 : (k₀ : ℝ) < Real.exp k₀ := by linarith [Real.add_one_le_exp (k₀ : ℝ)]
    have h8 : 4 < k₀ * η := (div_lt_iff₀ hη).mp h4
    have h9 : 4 * Real.exp (-(k₀ : ℝ)) < η := by
      have h10 := Real.exp_pos (-(k₀ : ℝ))
      have h11 : 4 < Real.exp k₀ * η := h8.trans (by nlinarith)
      calc 4 * Real.exp (-(k₀ : ℝ)) < Real.exp k₀ * η * Real.exp (-(k₀ : ℝ)) :=
            mul_lt_mul_of_pos_right h11 h10
        _ = Real.exp (-(k₀ : ℝ)) * Real.exp k₀ * η := by ring
        _ = η := by rw [h6, one_mul]
    linarith
  obtain ⟨k₀, h1, h2⟩ := hn
  have h3 := pU_eventually hβ0 (Ut_nonneg hV n) (Ut_main (l := l) hβ hV hVt n).2.1
    (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt ((β / 2 + 5) * 4 / η)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h3
  refine ⟨max N (max N₁ 1), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := by have : max N (max N₁ 1) < M := hM; omega
  have hMN : N ≤ M := by have : max N (max N₁ 1) < M := hM; omega
  have hMN₁ : N₁ ≤ M := by have : max N (max N₁ 1) < M := hM; omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h4 := hN₁ M hMN₁
  have h5 := fU_incr (l := l) hβ hV hVt h1 hM1
  have h6 := pU_le_ps (l := l) hβ hV hVt n
  have h7 := Us_lower (l := l) hβ hV hVt (box M)
  have h8 : ps β l V - η < fU β l (Us β l V) M := by
    rw [fU, lt_div_iff₀ hM2]
    have h9 : (bd (box M : Set Site) : ℝ) ≤ 4 * M := by exact_mod_cast bd_box_le M
    rw [card_box, Nat.cast_pow] at h7
    have h10 : (β / 2 + 5) * bd (box M : Set Site) ≤ (β / 2 + 5) * (4 * M) :=
      mul_le_mul_of_nonneg_left h9 (by linarith)
    have h11 : (β / 2 + 5) * 4 < M * η :=
      (div_lt_iff₀ hη).mp (hN.trans_le (by exact_mod_cast hMN))
    have h12 : (β / 2 + 5) * (4 * M) < η * (M : ℝ) ^ 2 := by nlinarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end limit

end LJ.Low
