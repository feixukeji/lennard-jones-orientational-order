import LJLow.Average
import LJLow.HardCore

/-!
# The lower bound `(A_l)` for solid partition functions

`avg_bound`: Finner's inequality applied to the pointwise inequality of `LJLow/Average.lean`.
`solid_lower`: the limit `M → ∞`; this is `(A_l)`, for connected regions.
`solid_lower_all`: the same for all finite sets.
-/

namespace LJ.Low

open Finset
open SimpleGraph (Reachable Adj)

/-! ### Sums over holes which touch a set -/

lemma exp_four_bound {t : ℝ} (ht : 3 ≤ t) : 2 * Real.exp (-(t - 2) * (4 : ℕ)) ≤ 1 := by
  have h1 : Real.exp (-(t - 2) * (4 : ℕ)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  have h2 := Real.exp_neg_one_lt_d9
  linarith

/-- The union bound for finite sums. -/
lemma sum_biUnion_le_sum_sum {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    (f : κ → ℝ) (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := sum_nonneg fun a _ => hf a
    linarith

open Classical in
lemma sum_touch_le (F : Finset (Finset Site)) (hF : ∀ H ∈ F, InH H) (R : Finset Site) {t : ℝ}
    (ht : 3 ≤ t) : ∑ H ∈ F with ¬ Disjoint H R, Real.exp (-t * bd (H : Set Site)) ≤ R.card := by
  have h1 : (F.filter fun H => ¬ Disjoint H R) ⊆ R.biUnion fun y => F.filter fun H => y ∈ H := by
    intro H hH
    obtain ⟨h1, h2⟩ := mem_filter.mp hH
    obtain ⟨y, hy, hyR⟩ := not_disjoint_iff.mp h2
    exact mem_biUnion.mpr ⟨y, hyR, mem_filter.mpr ⟨h1, hy⟩⟩
  calc _ ≤ ∑ H ∈ R.biUnion fun y => F.filter fun H => y ∈ H, Real.exp (-t * bd (H : Set Site)) :=
        sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => (Real.exp_pos _).le
    _ ≤ ∑ y ∈ R, ∑ H ∈ F with y ∈ H, Real.exp (-t * bd (H : Set Site)) :=
        sum_biUnion_le_sum_sum R _ _ fun _ => (Real.exp_pos _).le
    _ ≤ ∑ y ∈ R, 1 := by
        refine sum_le_sum fun y _ => ?_
        refine (sum_exp_inH y _ 4 (fun H hH => ?_) ht).trans (exp_four_bound ht)
        obtain ⟨h2, h3⟩ := mem_filter.mp hH
        exact ⟨hF H h2, h3, four_le_bd H.finite_toSet (coe_nonempty.mpr (hF H h2).1)⟩
    _ = R.card := by simp

/-- Sums over subsets factorize. -/
lemma sum_powerset_split {P : Type*} [DecidableEq P] (S : Finset P) (p : P → Prop) [DecidablePred p]
    (f g : Finset P → ℝ) :
    ∑ Y ∈ S.powerset, f (Y.filter p) * g (Y.filter fun a => ¬ p a) =
      (∑ A ∈ (S.filter p).powerset, f A) * ∑ B ∈ (S.filter fun a => ¬ p a).powerset, g B := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun Y => (Y.filter p, Y.filter fun a => ¬ p a)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp hY)),
      mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp hY))⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_product.mp hq
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp h1).trans (filter_subset _ _))
      ((mem_powerset.mp h2).trans (filter_subset _ _)))
  · intro Y _
    exact filter_union_filter_not_eq p Y
  · rintro ⟨A, B⟩ hq
    have h1 : A ⊆ S.filter p := mem_powerset.mp (mem_product.mp hq).1
    have h2 : B ⊆ S.filter fun a => ¬ p a := mem_powerset.mp (mem_product.mp hq).2
    refine Prod.ext ?_ ?_
    · show (A ∪ B).filter p = A
      rw [filter_union, filter_true_of_mem fun a ha => (mem_filter.mp (h1 ha)).2,
        filter_false_of_mem fun a ha => (mem_filter.mp (h2 ha)).2, union_empty]
    · show (A ∪ B).filter (fun a => ¬ p a) = B
      rw [filter_union, filter_false_of_mem fun a ha => not_not.mpr (mem_filter.mp (h1 ha)).2,
        filter_true_of_mem fun a ha => (mem_filter.mp (h2 ha)).2, empty_union]
  · intro Y _; rfl

lemma sum_powerset_prod_le {P : Type*} [DecidableEq P] (S : Finset P) (θ : P → ℝ)
    (hθ : ∀ a, 0 ≤ θ a) : ∑ Y ∈ S.powerset, ∏ a ∈ Y, θ a ≤ Real.exp (∑ a ∈ S, θ a) := by
  rw [← prod_add_one, Real.exp_sum]
  exact prod_le_prod₀ (fun a _ => add_nonneg (hθ a) zero_le_one) fun a _ => Real.add_one_le_exp _

/-! ### Finner's inequality -/

section avg

variable {β l t : ℝ} {U : Finset Site → ℝ} {E : Finset Site} {M : ℕ}

open Classical in
/-- The possible holes in the box. -/
noncomputable def holesQ (M : ℕ) : Finset (Finset Site) := (box M).powerset.filter InH

lemma mem_holesQ {H : Finset Site} : H ∈ holesQ M ↔ H ⊆ box M ∧ InH H := by
  classical
  rw [holesQ, mem_filter, mem_powerset]

/-- The weight of the holes which are not inside. -/
noncomputable def th (H : Finset Site) : ℝ := Real.exp (-3 * bd (H : Set Site))

open Classical in
/-- The weight of the holes inside a window `E`. -/
noncomputable def gin (β l : ℝ) (U : Finset Site → ℝ) (E : Finset Site) (Y : Finset (Finset Site)) :
    ℝ :=
  if IsSol E (E \ Y.biUnion id) ∧ scs (E \ (E \ Y.biUnion id)) = Y then
    wz β l (E \ Y.biUnion id) * ∏ H ∈ Y, U H else 0

open Classical in
/-- The functions in Finner's inequality. -/
noncomputable def gw (β l : ℝ) (U : Finset Site → ℝ) (E : Finset Site) (M : ℕ) (x : Site)
    (Y : Finset (Finset Site)) : ℝ :=
  if tr x E ⊆ box M then
    gin β l U (tr x E) (Y.filter fun H => H ⊆ tr x E ∧ Disjoint H (rim (tr x E))) *
      ∏ H ∈ Y.filter (fun H => ¬ (H ⊆ tr x E ∧ Disjoint H (rim (tr x E)))), th H
  else ∏ H ∈ Y, th H

lemma gin_nonneg (hU : ∀ H, 0 ≤ U H) (E : Finset Site) (Y : Finset (Finset Site)) :
    0 ≤ gin β l U E Y := by
  classical
  rw [gin]
  split_ifs
  · exact mul_nonneg (wz_pos _).le (prod_nonneg fun H _ => hU H)
  · exact le_rfl

lemma gw_nonneg (hU : ∀ H, 0 ≤ U H) (x : Site) (Y : Finset (Finset Site)) :
    0 ≤ gw β l U E M x Y := by
  classical
  rw [gw]
  split_ifs
  · exact mul_nonneg (gin_nonneg hU _ _) (prod_nonneg fun H _ => (Real.exp_pos _).le)
  · exact prod_nonneg fun H _ => (Real.exp_pos _).le

lemma sum_gin_le (hU : ∀ H, 0 ≤ U H) (E : Finset Site) (S : Finset (Finset Site)) :
    ∑ Y ∈ S.powerset, gin β l U E Y ≤ SS β l U E := by
  classical
  have h1 : ∑ Y ∈ S.powerset, gin β l U E Y =
      ∑ Y ∈ S.powerset with (IsSol E (E \ Y.biUnion id) ∧ scs (E \ (E \ Y.biUnion id)) = Y),
        gin β l U E Y := by
    rw [sum_filter]
    refine sum_congr rfl fun Y _ => ?_
    split_ifs with h
    · rfl
    · rw [gin, ite_eq_right h]
  rw [h1, SS]
  refine sum_le_sum_inj (fun Y => E \ Y.biUnion id) ?_ ?_ ?_ ?_
  · intro Y hY
    exact mem_Sol.mpr (mem_filter.mp hY).2.1
  · intro Y hY Z hZ h
    have h2 := (mem_filter.mp hY).2.2
    have h3 := (mem_filter.mp hZ).2.2
    have h' : E \ Y.biUnion id = E \ Z.biUnion id := h
    rw [← h2, ← h3, h']
  · intro Y hY
    have h2 := (mem_filter.mp hY).2
    show gin β l U E Y ≤ wz β l (E \ Y.biUnion id) * ∏ H ∈ scs (E \ (E \ Y.biUnion id)), U H
    rw [gin, ite_eq_left h2, h2.2]
  · intro C _
    exact mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H)

open Classical in
/-- The index sets in Finner's inequality. -/
noncomputable def Iw (E : Finset Site) (M : ℕ) (x : Site) : Finset (Finset Site) :=
  meets (tr x E) (holesQ M)

lemma mem_Iw {x : Site} {H : Finset Site} :
    H ∈ Iw E M x ↔ (H ⊆ box M ∧ InH H) ∧ ¬ Disjoint H (tr x E) := by
  rw [Iw, mem_meets, mem_holesQ]

/-- The sums in Finner's inequality, for the windows in the box. -/
lemma sum_gw_in (hU : ∀ H, 0 ≤ U H) (hUt : ∀ x H, U (tr x H) = U H) {x : Site}
    (hx : tr x E ⊆ box M) :
    ∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y ≤ SS β l U E * Real.exp (rim E).card := by
  classical
  set p : Finset Site → Prop := fun H => H ⊆ tr x E ∧ Disjoint H (rim (tr x E)) with hp
  have h1 : ∀ Y, gw β l U E M x Y = gin β l U (tr x E) (Y.filter p) *
      ∏ H ∈ Y.filter (fun H => ¬ p H), th H := by
    intro Y; rw [gw, ite_eq_left hx]
  simp_rw [h1]
  rw [sum_powerset_split (Iw E M x) p (gin β l U (tr x E)) fun B => ∏ H ∈ B, th H]
  have h2 := sum_gin_le (β := β) (l := l) hU (tr x E) ((Iw E M x).filter p)
  rw [SS_tr hUt] at h2
  refine mul_le_mul h2 ?_ (sum_nonneg fun Y _ => prod_nonneg fun H _ => (Real.exp_pos _).le)
    (SS_nonneg hU E)
  refine (sum_powerset_prod_le _ _ fun H => (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr ?_)
  have h3 := sum_touch_le (holesQ M) (fun H hH => (mem_holesQ.mp hH).2) (rim (tr x E)) (t := 3) le_rfl
  rw [rim_tr, card_tr, ← rim_tr] at h3
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun H hH => ?_)
    fun _ _ _ => (Real.exp_pos _).le) h3
  obtain ⟨h4, h5⟩ := mem_filter.mp hH
  obtain ⟨h6, h7⟩ := mem_Iw.mp h4
  refine mem_filter.mpr ⟨mem_holesQ.mpr h6, fun hd => h5 ?_⟩
  obtain ⟨y, hy, hyE⟩ := not_disjoint_iff.mp h7
  exact ⟨subset_of_sconn h6.2.2.1 hy hyE hd, hd⟩

/-- The sums in Finner's inequality, for the windows at the boundary. -/
lemma sum_gw_bd {x : Site} (hx : ¬ tr x E ⊆ box M) :
    ∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y ≤ Real.exp E.card := by
  classical
  have h1 : ∀ Y, gw β l U E M x Y = ∏ H ∈ Y, th H := by
    intro Y; rw [gw, ite_eq_right hx]
  simp_rw [h1]
  refine (sum_powerset_prod_le _ _ fun H => (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr ?_)
  have h3 := sum_touch_le (holesQ M) (fun H hH => (mem_holesQ.mp hH).2) (tr x E) (t := 3) le_rfl
  rw [card_tr] at h3
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun H hH => ?_)
    fun _ _ _ => (Real.exp_pos _).le) h3
  obtain ⟨h6, h7⟩ := mem_Iw.mp hH
  exact mem_filter.mpr ⟨mem_holesQ.mpr h6, h7⟩

/-- The value of `gw` at the holes of a solid set. -/
lemma log_gw {C : Finset Site} (h : IsSol (box M) C) (hQne : (box M).Nonempty)
    (hU0 : ∀ H ∈ scs (box M \ C), 0 < U H) (x : Site) :
    0 < gw β l U E M x (scs (box M \ C) ∩ Iw E M x) ∧
    (tr x E ⊆ box M → Real.log (gw β l U E M x (scs (box M \ C) ∩ Iw E M x)) =
      Real.log (wz β l (tr x E \ (inH (tr x E) (scs (box M \ C))).biUnion id) *
          ∏ H ∈ inH (tr x E) (scs (box M \ C)), U H) -
        3 * ∑ H ∈ outH (tr x E) (scs (box M \ C)), (bd (H : Set Site) : ℝ)) ∧
    (¬ tr x E ⊆ box M → Real.log (gw β l U E M x (scs (box M \ C) ∩ Iw E M x)) =
      -(3 * ∑ H ∈ meets (tr x E) (scs (box M \ C)), (bd (H : Set Site) : ℝ))) := by
  classical
  set Y := scs (box M \ C) with hY
  have hYH : ∀ H ∈ Y, H ⊆ box M ∧ InH H := fun H hH =>
    ⟨(h.hole_disjoint_rim hH).1, h.inH (box_pconn M) (h.nonempty hQne) hH⟩
  have hmeet : Y ∩ Iw E M x = meets (tr x E) Y := by
    ext H
    rw [mem_inter, mem_Iw, mem_meets]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hYH H h.1, h.2⟩⟩
  have hlogth : ∀ s : Finset (Finset Site), Real.log (∏ H ∈ s, th H) =
      -(3 * ∑ H ∈ s, (bd (H : Set Site) : ℝ)) := by
    intro s
    rw [Real.log_prod (f := th) fun H _ => (Real.exp_pos _).ne', mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun H _ => ?_
    rw [th, Real.log_exp]; ring
  have hthpos : ∀ s : Finset (Finset Site), 0 < ∏ H ∈ s, th H := fun s =>
    prod_pos fun H _ => Real.exp_pos _
  rw [hmeet]
  by_cases hx : tr x E ⊆ box M
  · have e1 : (meets (tr x E) Y).filter (fun H => H ⊆ tr x E ∧ Disjoint H (rim (tr x E))) =
        inH (tr x E) Y := by
      ext H
      rw [mem_filter, mem_meets, mem_inH]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hd => ?_⟩, h.2⟩⟩
      obtain ⟨y, hy⟩ := scs_nonempty h.1
      exact disjoint_left.mp hd hy (h.2.1 hy)
    have e2 : (meets (tr x E) Y).filter (fun H => ¬ (H ⊆ tr x E ∧ Disjoint H (rim (tr x E)))) =
        outH (tr x E) Y := by
      ext H
      rw [mem_filter, mem_meets, mem_outH]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨y, hy, hyE⟩ := not_disjoint_iff.mp h2
        exact ⟨h1, fun hd => h3 ⟨subset_of_sconn (mem_scs.mp h1).2.2.1 hy hyE hd, hd⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hd => h2 ?_⟩, fun h3 => h2 h3.2⟩
        exact disjoint_of_subset_right (fun y hy => (mem_rim.mp hy).1) hd
    have h1 := window_isSol (E := tr x E) h (box_pconn M) hQne
    have h2 : gw β l U E M x (meets (tr x E) Y) =
        (wz β l (tr x E \ (inH (tr x E) Y).biUnion id) * ∏ H ∈ inH (tr x E) Y, U H) *
          ∏ H ∈ outH (tr x E) Y, th H := by
      rw [gw, ite_eq_left hx, e1, e2, gin, ite_eq_left h1]
    have h3 : 0 < wz β l (tr x E \ (inH (tr x E) Y).biUnion id) * ∏ H ∈ inH (tr x E) Y, U H :=
      mul_pos (wz_pos _) (prod_pos fun H hH => hU0 H (mem_inH.mp hH).1)
    refine ⟨by rw [h2]; exact mul_pos h3 (hthpos _), fun _ => ?_, fun hn => absurd hx hn⟩
    rw [h2, Real.log_mul h3.ne' (hthpos _).ne', hlogth]
    ring
  · have h2 : gw β l U E M x (meets (tr x E) Y) = ∏ H ∈ meets (tr x E) Y, th H := by
      rw [gw, ite_eq_right hx]
    refine ⟨by rw [h2]; exact hthpos _, fun hn => absurd hn hx, fun _ => ?_⟩
    rw [h2, hlogth]

/-- The weight of a solid set in the box. -/
noncomputable def Gq (β l : ℝ) (U : Finset Site → ℝ) (M : ℕ) (C : Finset Site) : ℝ :=
  wz β l C * ∏ H ∈ scs (box M \ C), U H

lemma Gq_nonneg (hU : ∀ H, 0 ≤ U H) (C : Finset Site) : 0 ≤ Gq β l U M C :=
  mul_nonneg (wz_pos C).le (prod_nonneg fun H _ => hU H)

/-- The random part of the error. -/
noncomputable def errC (E : Finset Site) (M : ℕ) (C : Finset Site) : ℝ :=
  ∑ x ∈ winsIn E M, ∑ H ∈ outH (tr x E) (scs (box M \ C)), cH H +
    ∑ x ∈ winsBd E M, ∑ H ∈ meets (tr x E) (scs (box M \ C)), cH H

/-- The deterministic part of the error. -/
noncomputable def errA (β l : ℝ) (E : Finset Site) (M : ℕ) : ℝ :=
  |l| * E.card * ((M : ℝ) ^ 2 - (winsIn E M).card) +
    (winsIn E M).card * (β / 2 * bd (E : Set Site)) + (M : ℝ) ^ 2 * Real.log 4 +
    (winsBd E M).card * E.card * (2 * Real.log ((M : ℝ) ^ 2))

/-- Peierls estimate for the mean of a sum over the holes which touch a set. -/
lemma mean_touch (hU : ∀ H, 0 ≤ U H) (hM : 1 ≤ M) (ht : 5 ≤ t)
    (hP : ∀ H, U H * holeSum β l U (box M) H ≤ Real.exp (-t * bd (H : Set Site)) * SS β l U (box M))
    (R : Finset Site) (f : Finset Site → Finset (Finset Site))
    (hf : ∀ C, f C ⊆ meets R (scs (box M \ C))) :
    ∑ C ∈ Sol (box M), Gq β l U M C * ∑ H ∈ f C, cH H ≤ SS β l U (box M) * R.card := by
  classical
  have hQne : (box M).Nonempty := ⟨_, (box_min hM).1⟩
  have h1 : ∀ C ∈ Sol (box M), Gq β l U M C * ∑ H ∈ f C, cH H ≤
      ∑ H ∈ (holesQ M).filter (fun H => ¬ Disjoint H R),
        if H ∈ scs (box M \ C) then Gq β l U M C * cH H else 0 := by
    intro C hC
    have hC' := mem_Sol.mp hC
    rw [← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Gq_nonneg hU C)
    refine sum_le_sum_of_subset_of_nonneg (fun H hH => ?_) fun H _ _ => cH_nonneg H
    obtain ⟨h2, h3⟩ := mem_meets.mp (hf C hH)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_holesQ.mpr ⟨(hC'.hole_disjoint_rim h2).1,
      hC'.inH (box_pconn M) (hC'.nonempty hQne) h2⟩, h3⟩, h2⟩
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  have h2 : ∀ H ∈ (holesQ M).filter (fun H => ¬ Disjoint H R),
      ∑ C ∈ Sol (box M), (if H ∈ scs (box M \ C) then Gq β l U M C * cH H else 0) ≤
        SS β l U (box M) * Real.exp (-3 * bd (H : Set Site)) := by
    intro H hH
    have hHH := (mem_holesQ.mp (mem_filter.mp hH).1).2
    have h3 : ∑ C ∈ Sol (box M), (if H ∈ scs (box M \ C) then Gq β l U M C * cH H else 0) =
        cH H * (U H * holeSum β l U (box M) H) := by
      rw [← sum_filter, holeSum, mul_sum, mul_sum]
      refine sum_congr (by congr) fun C hC => ?_
      rw [Gq, ← mul_prod_erase _ _ (mem_filter.mp hC).2]
      ring
    rw [h3]
    have h4 := SS_nonneg (β := β) (l := l) hU (box M)
    calc _ ≤ Real.exp (2 * bd (H : Set Site)) *
          (Real.exp (-t * bd (H : Set Site)) * SS β l U (box M)) :=
          mul_le_mul (cH_le hHH.1) (hP H) (mul_nonneg (hU H) (holeSum_nonneg hU _ _))
            (Real.exp_pos _).le
      _ = SS β l U (box M) * Real.exp ((2 - t) * bd (H : Set Site)) := by
          rw [← mul_assoc, ← Real.exp_add, mul_comm]; ring_nf
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h4
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (SS_nonneg hU _)
  exact sum_touch_le (holesQ M) (fun H hH => (mem_holesQ.mp hH).2) R le_rfl

/-- **The averaged inequality.** -/
theorem avg_bound (hβ : 0 ≤ β) (hM : 1 ≤ M) (hne : E.Nonempty) (hE : PConn (E : Set Site))
    (hU : ∀ H, 0 ≤ U H) (hUt : ∀ x H, U (tr x H) = U H)
    (hUle : ∀ H : Finset Site, U H ≤ Real.exp ((l + 1) * H.card + β / 2 * bd (H : Set Site)))
    (ht : 5 ≤ t)
    (hP : ∀ H, U H * holeSum β l U (box M) H ≤
      Real.exp (-t * bd (H : Set Site)) * SS β l U (box M)) :
    E.card * Real.log (SS β l U (box M)) ≤
      (winsIn E M).card * (Real.log (SS β l U E) + 2 * (rim E).card) +
        (winsBd E M).card * (2 * E.card) + errA β l E M := by
  classical
  have hQne : (box M).Nonempty := ⟨_, (box_min hM).1⟩
  set k := E.card with hk
  have hk0 : 0 < k := card_pos.mpr hne
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  set S := SS β l U (box M) with hS
  have hSpos : 0 < S := SS_pos hU _
  have hSE : 0 < SS β l U E := SS_pos hU _
  -- the mean of the random error
  have hmean : ∑ C ∈ Sol (box M), Gq β l U M C * errC E M C ≤
      S * ((winsIn E M).card * (rim E).card + (winsBd E M).card * k) := by
    have h1 : ∀ C, Gq β l U M C * errC E M C =
        ∑ x ∈ winsIn E M, Gq β l U M C * ∑ H ∈ outH (tr x E) (scs (box M \ C)), cH H +
        ∑ x ∈ winsBd E M, Gq β l U M C * ∑ H ∈ meets (tr x E) (scs (box M \ C)), cH H := by
      intro C; rw [errC, mul_add, mul_sum, mul_sum]
    simp_rw [h1]
    rw [sum_add_distrib, sum_comm, sum_comm (s := Sol (box M)), mul_add]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ x ∈ winsIn E M, S * ((rim E).card : ℝ) := by
            refine sum_le_sum fun x _ => ?_
            have := mean_touch hU hM ht hP (rim (tr x E))
              (fun C => outH (tr x E) (scs (box M \ C))) fun C H hH =>
                mem_meets.mpr (mem_outH.mp hH)
            rwa [rim_tr, card_tr] at this
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    · calc _ ≤ ∑ x ∈ winsBd E M, S * (k : ℝ) := by
            refine sum_le_sum fun x _ => ?_
            have := mean_touch hU hM ht hP (tr x E)
              (fun C => meets (tr x E) (scs (box M \ C))) fun C => Subset.refl _
            rwa [card_tr] at this
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  -- the pointwise inequality in exponential form
  have hpt : ∀ C ∈ Sol (box M), Gq β l U M C * Real.exp (-(errA β l E M + errC E M C) / k) ≤
      ∏ x ∈ wins E M, gw β l U E M x (scs (box M \ C) ∩ Iw E M x) ^ (1 / k : ℝ) := by
    intro C hC
    have hC' := mem_Sol.mp hC
    by_cases h0 : ∀ H ∈ scs (box M \ C), 0 < U H
    · have h1 := pointwise (β := β) (l := l) hβ hM hne hE hUle hC' h0
      have hG : 0 < Gq β l U M C := mul_pos (wz_pos C) (prod_pos h0)
      have h2 := log_gw (β := β) (l := l) (E := E) hC' hQne h0
      have h3 : 0 < ∏ x ∈ wins E M, gw β l U E M x (scs (box M \ C) ∩ Iw E M x) ^ (1 / k : ℝ) :=
        prod_pos fun x _ => Real.rpow_pos_of_pos (h2 x).1 _
      rw [← Real.log_le_log_iff (mul_pos hG (Real.exp_pos _)) h3, Real.log_mul hG.ne'
        (Real.exp_pos _).ne', Real.log_exp, Real.log_prod fun x _ =>
        (Real.rpow_pos_of_pos (h2 x).1 _).ne']
      have h4 : ∑ x ∈ wins E M, Real.log (gw β l U E M x (scs (box M \ C) ∩ Iw E M x) ^ (1 / k : ℝ)) =
          1 / k * ∑ x ∈ wins E M, Real.log (gw β l U E M x (scs (box M \ C) ∩ Iw E M x)) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => Real.log_rpow (h2 x).1 _
      have h5 := sum_wins E M fun x => Real.log (gw β l U E M x (scs (box M \ C) ∩ Iw E M x))
      have h8 : ∑ x ∈ winsIn E M, Real.log (gw β l U E M x (scs (box M \ C) ∩ Iw E M x)) = _ :=
        sum_congr rfl fun x hx => (h2 x).2.1 (mem_filter.mp hx).2
      have h9 : ∑ x ∈ winsBd E M, Real.log (gw β l U E M x (scs (box M \ C) ∩ Iw E M x)) = _ :=
        sum_congr rfl fun x hx => (h2 x).2.2 (mem_filter.mp hx).2
      rw [h4, h5, h8, h9, sum_neg_distrib]
      have h6 : (k : ℝ) * Real.log (Gq β l U M C) ≤ _ := h1
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hkR]
      have h7 : (Real.log (Gq β l U M C) + -(errA β l E M + errC E M C) / k) * k =
          k * Real.log (Gq β l U M C) - (errA β l E M + errC E M C) := by
        field_simp
        ring
      rw [h7, errA, errC]
      linarith
    · push Not at h0
      obtain ⟨H, hH, hH0⟩ := h0
      have h1 : Gq β l U M C = 0 := by
        rw [Gq, prod_eq_zero hH (le_antisymm hH0 (hU H)), mul_zero]
      rw [h1, zero_mul]
      exact prod_nonneg fun x _ => Real.rpow_nonneg (gw_nonneg hU x _) _
  -- Finner's inequality
  have hfin : ∑ C ∈ Sol (box M), Gq β l U M C * Real.exp (-(errA β l E M + errC E M C) / k) ≤
      ∏ x ∈ wins E M, (∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y) ^ (1 / k : ℝ) := by
    have h1 := finner (wins E M) hk0 (Iw E M) (gw β l U E M) (fun x Y => gw_nonneg hU x Y)
      (holesQ M) (by
        intro H hH
        obtain ⟨h1, h2⟩ := mem_holesQ.mp hH
        obtain ⟨y, hy⟩ := h2.1
        rw [hk, ← card_windows (E := E) (h1 hy)]
        refine card_le_card fun x hx => ?_
        obtain ⟨h3, h4⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h3, mem_Iw.mpr ⟨⟨h1, h2⟩, not_disjoint_iff.mpr ⟨y, hy, h4⟩⟩⟩)
    have h2 : ∀ x, holesQ M ∩ Iw E M x = Iw E M x := fun x =>
      inter_eq_right.mpr fun H hH => mem_holesQ.mpr (mem_Iw.mp hH).1
    simp_rw [h2] at h1
    refine le_trans ?_ h1
    refine sum_le_sum_inj (fun C => scs (box M \ C)) ?_ ?_ hpt ?_
    · intro C hC
      have hC' := mem_Sol.mp hC
      exact mem_powerset.mpr fun H hH => mem_holesQ.mpr ⟨(hC'.hole_disjoint_rim hH).1,
        hC'.inH (box_pconn M) (hC'.nonempty hQne) hH⟩
    · intro C hC D hD h
      have h3 : box M \ C = box M \ D := by
        rw [← scs_biUnion (box M \ C), ← scs_biUnion (box M \ D)]
        exact congrArg (fun Y : Finset (Finset Site) => Y.biUnion id) h
      rw [← Finset.sdiff_sdiff_eq_self (mem_Sol.mp hC).sub, h3,
        Finset.sdiff_sdiff_eq_self (mem_Sol.mp hD).sub]
    · intro Y _
      exact prod_nonneg fun x _ => Real.rpow_nonneg (gw_nonneg hU x _) _
  -- the right side
  have hright : ∏ x ∈ wins E M, (∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y) ^ (1 / k : ℝ) ≤
      Real.exp (((winsIn E M).card * (Real.log (SS β l U E) + (rim E).card) +
        (winsBd E M).card * k) / k) := by
    have h0 : ∀ x, 0 ≤ ∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y := fun x =>
      sum_nonneg fun Y _ => gw_nonneg hU x Y
    have h1 : ∀ x ∈ winsIn E M, (∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y) ^ (1 / k : ℝ) ≤
        Real.exp ((Real.log (SS β l U E) + (rim E).card) / k) := by
      intro x hx
      refine (Real.rpow_le_rpow (h0 x) (sum_gw_in hU hUt (mem_filter.mp hx).2)
        (by positivity)).trans (le_of_eq ?_)
      rw [Real.rpow_def_of_pos (mul_pos hSE (Real.exp_pos _)), Real.log_mul hSE.ne'
        (Real.exp_pos _).ne', Real.log_exp]
      ring_nf
    have h2 : ∀ x ∈ winsBd E M, (∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y) ^ (1 / k : ℝ) ≤
        Real.exp 1 := by
      intro x hx
      refine (Real.rpow_le_rpow (h0 x) (sum_gw_bd (mem_filter.mp hx).2)
        (by positivity)).trans (le_of_eq ?_)
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← hk]
      field_simp
    have h3 : ∏ x ∈ wins E M, (∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y) ^ (1 / k : ℝ) =
        (∏ x ∈ winsIn E M, (∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y) ^ (1 / k : ℝ)) *
          ∏ x ∈ winsBd E M, (∑ Y ∈ (Iw E M x).powerset, gw β l U E M x Y) ^ (1 / k : ℝ) :=
      (prod_filter_mul_prod_filter_not _ _ _).symm
    rw [h3]
    refine (mul_le_mul (prod_le_prod₀ (fun x _ => Real.rpow_nonneg (h0 x) _) h1)
      (prod_le_prod₀ (fun x _ => Real.rpow_nonneg (h0 x) _) h2)
      (prod_nonneg fun x _ => Real.rpow_nonneg (h0 x) _)
      (prod_nonneg fun x _ => (Real.exp_pos _).le)).trans (le_of_eq ?_)
    rw [prod_const, prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    field_simp
  -- Jensen's inequality
  set B : ℝ := (winsIn E M).card * (rim E).card + (winsBd E M).card * k with hB
  have hjensen : S * Real.exp (-(errA β l E M + B) / k) ≤
      ∑ C ∈ Sol (box M), Gq β l U M C * Real.exp (-(errA β l E M + errC E M C) / k) := by
    have h1 : ∀ C, Real.exp (-(errA β l E M + B) / k) * (1 + (B - errC E M C) / k) ≤
        Real.exp (-(errA β l E M + errC E M C) / k) := by
      intro C
      have h2 : -(errA β l E M + errC E M C) / k =
          -(errA β l E M + B) / k + (B - errC E M C) / k := by ring
      rw [h2, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp ((B - errC E M C) / k)]
    have h3 : ∑ C ∈ Sol (box M), Gq β l U M C * (Real.exp (-(errA β l E M + B) / k) *
        (1 + (B - errC E M C) / k)) = Real.exp (-(errA β l E M + B) / k) *
        (S + (S * B - ∑ C ∈ Sol (box M), Gq β l U M C * errC E M C) / k) := by
      have h4 : S = ∑ C ∈ Sol (box M), Gq β l U M C := rfl
      rw [h4, sum_mul, ← sum_sub_distrib, sum_div, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun C _ => by ring
    calc _ ≤ Real.exp (-(errA β l E M + B) / k) *
          (S + (S * B - ∑ C ∈ Sol (box M), Gq β l U M C * errC E M C) / k) := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have : 0 ≤ (S * B - ∑ C ∈ Sol (box M), Gq β l U M C * errC E M C) / k :=
            div_nonneg (sub_nonneg.mpr hmean) hkR.le
          linarith
      _ = _ := h3.symm
      _ ≤ _ := sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (h1 C) (Gq_nonneg hU C)
  have hfinal := (hjensen.trans hfin).trans hright
  have h1 := Real.log_le_log (mul_pos hSpos (Real.exp_pos _)) hfinal
  rw [Real.log_mul hSpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hkR.le
  have h3 : (k : ℝ) * (Real.log S + -(errA β l E M + B) / k) =
      k * Real.log S - (errA β l E M + B) := by field_simp; ring
  rw [h3, mul_div_cancel₀ _ hkR.ne', hB] at h2
  linarith

end avg

end LJ.Low
