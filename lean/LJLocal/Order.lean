import LJLocal.Packing

/-!
# Elimination orders and iterated integration

The hexagonal wheels are purely combinatorial here: `ν i : Fin 6 → Fin N` are the six labelled
neighbours of `i ∈ H`.
-/

open MeasureTheory
open scoped ENNReal
open Fin.NatCast

namespace LJ.Local

variable {N : ℕ}

/-- Vertices with their anchors, in elimination order. -/
abbrev OList (N : ℕ) := List (Fin N × List (Fin N))

def placed (L : OList N) : List (Fin N) := L.map Prod.fst

/-- Edges of the triangulated wheels. -/
def Adj (H : Finset (Fin N)) (ν : Fin N → Fin 6 → Fin N) (i j : Fin N) : Prop :=
  (i ∈ H ∧ ∃ k, j = ν i k) ∨ (j ∈ H ∧ ∃ k, i = ν j k) ∨
    (∃ h ∈ H, ∃ k, (i = ν h k ∧ j = ν h (k + 1)) ∨ (j = ν h k ∧ i = ν h (k + 1)))

/-- Admissible anchor lists. -/
def GoodA (R : Fin N → Fin N → Prop) (p : Fin N) (A : List (Fin N)) : Prop :=
  A = [] ∨ (∃ q, A = [q]) ∨ (∃ q q', A = [q, q'] ∧ q ≠ q' ∧ R p q ∧ R p q' ∧ R q q')

inductive Valid (R : Fin N → Fin N → Prop) : OList N → Prop
  | nil : Valid R []
  | snoc {L p A} : Valid R L → p ∉ placed L → (∀ q ∈ A, q ∈ placed L) → GoodA R p A →
      Valid R (L ++ [(p, A)])

/-- Number of vertices with fewer than two anchors. -/
def cost (L : OList N) : ℕ := L.countP fun e => e.2.length ≠ 2

def add (L : OList N) (p : Fin N) (A : List (Fin N)) : OList N :=
  if p ∈ placed L then L else L ++ [(p, A)]

lemma placed_append (L : OList N) (p : Fin N) (A : List (Fin N)) :
    placed (L ++ [(p, A)]) = placed L ++ [p] := by simp [placed]

lemma add_spec {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L) (p : Fin N)
    (A : List (Fin N)) (hA : ∀ q ∈ A, q ∈ placed L) (hg : GoodA R p A) :
    Valid R (add L p A) ∧ (∀ q, q ∈ placed (add L p A) ↔ q ∈ placed L ∨ q = p) ∧
      cost (add L p A) ≤ cost L + (if A.length = 2 then 0 else 1) := by
  unfold add
  split
  · rename_i h
    refine ⟨hL, fun q => ⟨Or.inl, fun hq => ?_⟩, Nat.le_add_right _ _⟩
    rcases hq with hq | hq
    · exact hq
    · rwa [hq]
  · rename_i h
    refine ⟨Valid.snoc hL h hA hg, fun q => ?_, ?_⟩
    · rw [placed_append, List.mem_append, List.mem_singleton]
    · unfold cost
      rw [List.countP_append]
      by_cases h2 : A.length = 2
      · simp [h2]
      · simp [h2]

section Wheel

variable (H : Finset (Fin N)) (ν : Fin N → Fin 6 → Fin N)

/-- Completing a wheel from one placed spoke costs nothing. -/
lemma wheel (hself : ∀ i ∈ H, ∀ k, ν i k ≠ i) (hinj : ∀ i ∈ H, Function.Injective (ν i))
    {L : OList N} (hL : Valid (Adj H ν) L) {i : Fin N} (hi : i ∈ H) (hiP : i ∈ placed L)
    (m : Fin 6) (hm : ν i m ∈ placed L) :
    ∃ L', Valid (Adj H ν) L' ∧ (∀ q ∈ placed L, q ∈ placed L') ∧ (∀ k, ν i k ∈ placed L') ∧
      cost L' ≤ cost L := by
  have key : ∀ t : ℕ, ∃ L', Valid (Adj H ν) L' ∧ (∀ q ∈ placed L, q ∈ placed L') ∧
      (∀ s ≤ t, ν i (m + (s : Fin 6)) ∈ placed L') ∧ cost L' ≤ cost L := by
    intro t
    induction t with
    | zero =>
      refine ⟨L, hL, fun _ h => h, fun s hs => ?_, le_rfl⟩
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      simpa using hm
    | succ t ih =>
      obtain ⟨L1, h1, h2, h3, h4⟩ := ih
      set a := m + (t : Fin 6) with ha
      have hsucc : m + ((t + 1 : ℕ) : Fin 6) = a + 1 := by
        rw [ha, Nat.cast_add, Nat.cast_one, add_assoc]
      have haP : ν i a ∈ placed L1 := h3 t le_rfl
      have hne : i ≠ ν i a := (hself i hi a).symm
      have hg : GoodA (Adj H ν) (ν i (a + 1)) [i, ν i a] := by
        refine Or.inr (Or.inr ⟨i, ν i a, rfl, hne, ?_, ?_, ?_⟩)
        · exact Or.inr (Or.inl ⟨hi, a + 1, rfl⟩)
        · exact Or.inr (Or.inr ⟨i, hi, a, Or.inr ⟨rfl, rfl⟩⟩)
        · exact Or.inl ⟨hi, a, rfl⟩
      obtain ⟨b1, b2, b3⟩ := add_spec h1 (ν i (a + 1)) [i, ν i a] (by
        intro q hq
        rcases List.mem_pair.mp hq with rfl | rfl
        · exact h2 _ hiP
        · exact haP) hg
      refine ⟨_, b1, fun q hq => (b2 q).mpr (Or.inl (h2 q hq)), fun s hs => ?_, ?_⟩
      · rcases Nat.of_le_succ hs with hs | hs
        · exact (b2 _).mpr (Or.inl (h3 s hs))
        · rw [hs, hsucc]; exact (b2 _).mpr (Or.inr rfl)
      · exact (b3.trans (by simp)).trans h4
  obtain ⟨L', h1, h2, h3, h4⟩ := key 5
  refine ⟨L', h1, h2, fun k => ?_, h4⟩
  have : ∀ k m : Fin 6, ∃ s : ℕ, s ≤ 5 ∧ m + (s : Fin 6) = k := by
    intro k m
    refine ⟨(k - m).val, Nat.lt_succ_iff.mp (k - m).isLt, ?_⟩
    rw [Fin.cast_val_eq_self, add_sub_cancel]
  obtain ⟨s, hs, e⟩ := this k m
  rw [← e]; exact h3 s hs

/-- Existence of an elimination order with few under-anchored vertices. -/
theorem elimination (hself : ∀ i ∈ H, ∀ k, ν i k ≠ i) (hinj : ∀ i ∈ H, Function.Injective (ν i))
    (hsym : ∀ i ∈ H, ∀ j ∈ H, ∀ k, j = ν i k → ∃ m, ν j m = i)
    (hout : ∀ S ⊆ H, S.Nonempty → ∃ i ∈ S, ∃ k, ν i k ∉ S) :
    ∃ L : OList N, Valid (Adj H ν) L ∧ (∀ i, i ∈ placed L) ∧
      cost L ≤ 2 * (H.filter fun i => ∃ k, ν i k ∉ H).card + (Finset.univ \ H).card := by
  classical
  set bd := H.filter fun i => ∃ k, ν i k ∉ H with hbd
  -- process all wheels
  have main : ∀ n : ℕ, ∀ (L : OList N) (C : Finset (Fin N)), (H \ C).card = n → Valid (Adj H ν) L →
      C ⊆ H → (∀ i ∈ C, i ∈ placed L) → (∀ i ∈ C, ∀ k, ν i k ∈ placed L) →
      cost L ≤ 2 * (C ∩ bd).card →
      ∃ L' : OList N, Valid (Adj H ν) L' ∧ (∀ i ∈ H, i ∈ placed L') ∧ cost L' ≤ 2 * bd.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro L C hn hL hCH hCP hCw hc
      by_cases hdone : H ⊆ C
      · refine ⟨L, hL, fun i hi => hCP i (hdone hi), hc.trans ?_⟩
        exact Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_right)
      have step : ∀ (L' : OList N) (j : Fin N), j ∈ H → j ∉ C → Valid (Adj H ν) L' →
          (∀ q ∈ placed L, q ∈ placed L') → j ∈ placed L' → (∀ k, ν j k ∈ placed L') →
          cost L' ≤ 2 * (insert j C ∩ bd).card →
          ∃ L'' : OList N, Valid (Adj H ν) L'' ∧ (∀ i ∈ H, i ∈ placed L'') ∧
            cost L'' ≤ 2 * bd.card := by
        intro L' j hjH hjC hL' hmono hjP hjw hc'
        refine ih (H \ insert j C).card ?_ L' (insert j C) rfl hL' ?_ ?_ ?_ hc'
        · rw [← hn]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset
            (Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _))]
          exact ⟨j, Finset.mem_sdiff.mpr ⟨hjH, hjC⟩,
            fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)⟩
        · exact Finset.insert_subset hjH hCH
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hjP
          · exact hmono i (hCP i hi)
        · intro i hi k
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hjw k
          · exact hmono _ (hCw i hi k)
      by_cases hgrow : ∃ i ∈ C, ∃ k, ν i k ∈ H ∧ ν i k ∉ C
      · obtain ⟨i, hiC, k, hjH, hjC⟩ := hgrow
        obtain ⟨m, hm⟩ := hsym i (hCH hiC) (ν i k) hjH k rfl
        have hjP : ν i k ∈ placed L := hCw i hiC k
        have hmP : ν (ν i k) m ∈ placed L := by rw [hm]; exact hCP i hiC
        obtain ⟨L', a1, a2, a3, a4⟩ := wheel H ν hself hinj hL hjH hjP m hmP
        refine step L' _ hjH hjC a1 a2 (a2 _ hjP) a3 (a4.trans (hc.trans ?_))
        exact Nat.mul_le_mul_left 2 (Finset.card_le_card
          (Finset.inter_subset_inter (Finset.subset_insert _ _) le_rfl))
      · -- start a new component at a boundary vertex
        have hne : (H \ C).Nonempty := Finset.sdiff_nonempty.mpr hdone
        obtain ⟨i, hi, k, hk⟩ := hout (H \ C) Finset.sdiff_subset hne
        rw [Finset.mem_sdiff] at hi
        obtain ⟨hiH, hiC⟩ := hi
        have hkH : ν i k ∉ H := by
          intro h
          have hkC : ν i k ∈ C := by
            by_contra h'
            exact hk (Finset.mem_sdiff.mpr ⟨h, h'⟩)
          obtain ⟨m, hm⟩ := hsym i hiH (ν i k) h k rfl
          exact hgrow ⟨ν i k, hkC, m, by rw [hm]; exact ⟨hiH, hiC⟩⟩
        have hib : i ∈ bd := Finset.mem_filter.mpr ⟨hiH, k, hkH⟩
        obtain ⟨b1, b2, b3⟩ := add_spec hL i [] (by simp) (Or.inl rfl)
        have hiP1 : i ∈ placed (add L i []) := (b2 i).mpr (Or.inr rfl)
        obtain ⟨c1, c2, c3⟩ := add_spec b1 (ν i 0) [i] (fun q hq => by
          rw [List.mem_singleton.mp hq]; exact hiP1) (Or.inr (Or.inl ⟨i, rfl⟩))
        obtain ⟨L', a1, a2, a3, a4⟩ := wheel H ν hself hinj c1 hiH ((c2 i).mpr (Or.inl hiP1)) 0
          ((c2 _).mpr (Or.inr rfl))
        have hmono : ∀ q ∈ placed L, q ∈ placed L' := fun q hq =>
          a2 q ((c2 q).mpr (Or.inl ((b2 q).mpr (Or.inl hq))))
        refine step L' i hiH hiC a1 hmono (a2 _ ((c2 i).mpr (Or.inl hiP1))) a3 ?_
        have hcard : (insert i C ∩ bd).card = (C ∩ bd).card + 1 := by
          rw [Finset.insert_inter_of_mem hib, Finset.card_insert_of_notMem
            (fun h => hiC (Finset.mem_inter.mp h).1)]
        have e1 : cost (add L i []) ≤ cost L + 1 := by simpa using b3
        have e2 : cost (add (add L i []) (ν i 0) [i]) ≤ cost (add L i []) + 1 := by
          simpa using c3
        omega
  obtain ⟨L1, h1, h2, h3⟩ := main _ [] ∅ rfl Valid.nil (Finset.empty_subset _) (by simp) (by simp)
    (Nat.zero_le _)
  -- add the remaining vertices
  have rest : ∀ l : List (Fin N), (∀ q ∈ l, q ∈ placed L1 ∨ q ∈ Finset.univ \ H) →
      ∀ (L : OList N) (T : Finset (Fin N)), Valid (Adj H ν) L → (∀ q ∈ placed L1, q ∈ placed L) →
      T ⊆ Finset.univ \ H → (∀ q ∈ T, q ∈ placed L) → cost L ≤ 2 * bd.card + T.card →
      ∃ L' : OList N, Valid (Adj H ν) L' ∧ (∀ q ∈ placed L, q ∈ placed L') ∧
        (∀ q ∈ l, q ∈ placed L') ∧ cost L' ≤ 2 * bd.card + (Finset.univ \ H).card := by
    intro l
    induction l with
    | nil =>
      intro _ L T hL _ hT _ hc
      exact ⟨L, hL, fun _ h => h, by simp,
        hc.trans (Nat.add_le_add_left (Finset.card_le_card hT) _)⟩
    | cons p l ih =>
      intro hl L T hL h1' hT hTP hc
      have hl' := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      by_cases hp : p ∈ placed L
      · obtain ⟨L', a1, a2, a3, a4⟩ := ih hl' L T hL h1' hT hTP hc
        refine ⟨L', a1, a2, fun q hq => ?_, a4⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact a2 _ hp
        · exact a3 q hq
      · have hpH : p ∈ Finset.univ \ H := by
          rcases hl p (List.mem_cons_self ..) with h | h
          · exact absurd (h1' p h) hp
          · exact h
        obtain ⟨b1, b2, b3⟩ := add_spec hL p [] (by simp) (Or.inl rfl)
        have hpT : p ∉ T := fun h => hp (hTP p h)
        obtain ⟨L', a1, a2, a3, a4⟩ := ih hl' (add L p []) (insert p T) b1
          (fun q hq => (b2 q).mpr (Or.inl (h1' q hq))) (Finset.insert_subset hpH hT)
          (fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact (b2 _).mpr (Or.inr rfl)
            · exact (b2 _).mpr (Or.inl (hTP q hq)))
          (by
            rw [Finset.card_insert_of_notMem hpT]
            have : cost (add L p []) ≤ cost L + 1 := by simpa using b3
            omega)
        refine ⟨L', a1, fun q hq => a2 q ((b2 q).mpr (Or.inl hq)), fun q hq => ?_, a4⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact a2 _ ((b2 _).mpr (Or.inr rfl))
        · exact a3 q hq
  obtain ⟨L', a1, a2, a3, a4⟩ := rest (Finset.univ : Finset (Fin N)).toList
    (fun q _ => by
      by_cases h : q ∈ H
      · exact Or.inl (h2 q h)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    L1 ∅ h1 (fun _ h => h) (Finset.empty_subset _) (by simp) (by simpa using h3)
  exact ⟨L', a1, fun i => a3 i (Finset.mem_toList.mpr (Finset.mem_univ _)), a4⟩

end Wheel

/-! ### Facts on valid orders -/

lemma Valid.mem_placed {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L) :
    ∀ e ∈ L, e.1 ∈ placed L ∧ ∀ q ∈ e.2, q ∈ placed L := by
  induction hL with
  | nil => simp
  | snoc hL hp hA _ ih =>
    intro e he
    rw [placed_append]
    rcases List.mem_append.mp he with he | he
    · exact ⟨List.mem_append_left _ (ih e he).1,
        fun q hq => List.mem_append_left _ ((ih e he).2 q hq)⟩
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨List.mem_append_right _ (by simp), fun q hq => List.mem_append_left _ (hA q hq)⟩

lemma Valid.good {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L) :
    ∀ e ∈ L, GoodA R e.1 e.2 := by
  induction hL with
  | nil => simp
  | snoc _ _ _ hg ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · rw [List.mem_singleton] at he
      subst he; exact hg

lemma Valid.nodup {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L) :
    (placed L).Nodup := by
  induction hL with
  | nil => simp [placed]
  | snoc _ hp _ _ ih =>
    rw [placed_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun a ha b hb e => hp ?_⟩
    rw [List.mem_singleton] at hb
    rw [← hb, ← e]; exact ha

/-- The pairs used by an order are distinct. -/
lemma Valid.sum_le {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L)
    (w : Fin N → Fin N → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hd : ∀ i, w i i = 0) :
    (L.map fun e => if e.2.length = 2 then (e.2.map (w e.1)).sum else 0).sum ≤
      (∑ i ∈ (placed L).toFinset, ∑ j ∈ (placed L).toFinset, w i j) / 2 := by
  induction hL with
  | nil => simp [placed]
  | @snoc L p A hL hp hA hg ih =>
    have hpf : p ∉ (placed L).toFinset := by rwa [List.mem_toFinset]
    have hS : (placed (L ++ [(p, A)])).toFinset = insert p (placed L).toFinset := by
      rw [placed_append, List.toFinset_append]
      simp [Finset.union_comm]
    have hnew : (if A.length = 2 then (A.map (w p)).sum else 0) ≤
        ∑ j ∈ (placed L).toFinset, w p j := by
      have h0 : 0 ≤ ∑ j ∈ (placed L).toFinset, w p j := Finset.sum_nonneg fun _ _ => hw _ _
      split
      swap
      · exact h0
      rename_i h2
      rcases hg with h | ⟨q, h⟩ | ⟨q, q', h, hne, _⟩
      · rw [h] at h2; simp at h2
      · rw [h] at h2; simp at h2
      · have e : (A.map (w p)).sum = ∑ j ∈ ({q, q'} : Finset (Fin N)), w p j := by
          rw [h, Finset.sum_pair hne]; simp
        rw [e]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _ _)
        intro j hj
        rw [List.mem_toFinset]
        refine hA j ?_
        rw [h]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · rw [Finset.mem_singleton.mp hj]; simp
    have hbig : ∑ i ∈ insert p (placed L).toFinset, ∑ j ∈ insert p (placed L).toFinset, w i j =
        (∑ i ∈ (placed L).toFinset, ∑ j ∈ (placed L).toFinset, w i j) +
          2 * ∑ j ∈ (placed L).toFinset, w p j := by
      rw [Finset.sum_insert hpf, Finset.sum_insert hpf, hd, zero_add]
      simp only [Finset.sum_insert hpf, Finset.sum_add_distrib]
      have : ∑ i ∈ (placed L).toFinset, w i p = ∑ j ∈ (placed L).toFinset, w p j :=
        Finset.sum_congr rfl fun i _ => hs _ _
      rw [this]; ring
    rw [List.map_append, List.sum_append, hS, hbig]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith

/-! ### Iterated integration along an order -/

section Iterate

variable {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]

lemma lmarginal_mul_const' (s : Finset (Fin N)) (f : (Fin N → α) → ℝ≥0∞) (hf : Measurable f)
    (c : ℝ≥0∞) (x : Fin N → α) :
    (∫⋯∫⁻_s, fun y => f y * c ∂(fun _ => volume)) x =
      (∫⋯∫⁻_s, f ∂(fun _ => volume)) x * c := by
  unfold lmarginal
  exact lintegral_mul_const c (hf.comp measurable_updateFinset)

lemma measurable_prod_list (g : Fin N × List (Fin N) → (Fin N → α) → ℝ≥0∞)
    (hg : ∀ e, Measurable (g e)) (L : OList N) :
    Measurable fun x => (L.map fun e => g e x).prod := by
  induction L with
  | nil => simp
  | cons e L ih => simpa using (hg e).fun_mul ih

lemma iterate {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L)
    (g : Fin N × List (Fin N) → (Fin N → α) → ℝ≥0∞) (hg : ∀ e, Measurable (g e))
    (hdep : ∀ e x y, x e.1 = y e.1 → (∀ q ∈ e.2, x q = y q) → g e x = g e y)
    (c : Fin N × List (Fin N) → ℝ≥0∞)
    (hc : ∀ e ∈ L, ∀ x : Fin N → α, ∫⁻ t, g e (Function.update x e.1 t) ≤ c e)
    (x : Fin N → α) :
    (∫⋯∫⁻_(placed L).toFinset, fun y => (L.map fun e => g e y).prod ∂(fun _ => volume)) x ≤
      (L.map c).prod := by
  induction hL generalizing x with
  | nil => simp [placed]
  | @snoc L p A hL hp hA _ ih =>
    have hpf : p ∉ (placed L).toFinset := by rwa [List.mem_toFinset]
    have hS : (placed (L ++ [(p, A)])).toFinset = insert p (placed L).toFinset := by
      rw [placed_append, List.toFinset_append]
      simp [Finset.union_comm]
    set P : (Fin N → α) → ℝ≥0∞ := fun y => (L.map fun e => g e y).prod with hP
    have hPm : Measurable P := measurable_prod_list g hg L
    have hprod : (fun y => ((L ++ [(p, A)]).map fun e => g e y).prod) =
        fun y => P y * g (p, A) y := by
      funext y; simp [hP]
    have hPup : ∀ y t, P (Function.update y p t) = P y := by
      intro y t
      simp only [hP]
      congr 1
      refine List.map_congr_left fun e he => hdep e _ _ ?_ fun q hq => ?_
      · have h1 := (hL.mem_placed e he).1
        exact Function.update_of_ne (fun h => hp (by rw [← h]; exact h1)) _ _
      · have h1 := (hL.mem_placed e he).2 q hq
        exact Function.update_of_ne (fun h => hp (by rw [← h]; exact h1)) _ _
    rw [hS, hprod, lmarginal_insert' _ (hPm.fun_mul (hg _)) hpf]
    have hle : ∀ y, (∫⁻ t, P (Function.update y p t) * g (p, A) (Function.update y p t)) ≤
        P y * c (p, A) := by
      intro y
      simp only [hPup]
      have hm : Measurable fun t => g (p, A) (Function.update y p t) :=
        (hg _).comp (measurable_update y)
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul_right (hc (p, A) (by simp) y) _
    refine (lmarginal_mono hle x).trans ?_
    rw [lmarginal_mul_const' _ _ hPm]
    have := ih (fun e he => hc e (List.mem_append_left _ he)) x
    refine (mul_le_mul_left this _).trans (le_of_eq ?_)
    simp

lemma lintegral_prod_le {R : Fin N → Fin N → Prop} {L : OList N} (hL : Valid R L)
    (hall : ∀ i, i ∈ placed L)
    (g : Fin N × List (Fin N) → (Fin N → α) → ℝ≥0∞) (hg : ∀ e, Measurable (g e))
    (hdep : ∀ e x y, x e.1 = y e.1 → (∀ q ∈ e.2, x q = y q) → g e x = g e y)
    (c : Fin N × List (Fin N) → ℝ≥0∞)
    (hc : ∀ e ∈ L, ∀ x : Fin N → α, ∫⁻ t, g e (Function.update x e.1 t) ≤ c e)
    [Nonempty α] :
    ∫⁻ x : Fin N → α, (L.map fun e => g e x).prod ≤ (L.map c).prod := by
  have huniv : (placed L).toFinset = Finset.univ := by
    ext i; simp [hall i]
  have x0 : Fin N → α := fun _ => Classical.arbitrary α
  have := iterate hL g hg hdep c hc x0
  rw [huniv, lmarginal_univ] at this
  exact this

end Iterate

end LJ.Local
