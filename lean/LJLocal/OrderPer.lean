import LJLocal.Order

/-!
# Elimination orders on a quotient

As in `Order.lean`, but a neighbour is a pair (label, translation): the lifted vertex
`(j, g)` is particle `j` translated by the period `g`.  Anchors are relative to the placed
vertex at translation `0`.
-/

open MeasureTheory
open scoped ENNReal
open Fin.NatCast

namespace LJ.Local.Per

open LJ.Local

variable {N : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

abbrev PList (N : ℕ) (G : Type*) := List (Fin N × List (Fin N × G))

def placed (L : PList N G) : List (Fin N) := L.map Prod.fst

def shift (g : G) (b : Fin N × G) : Fin N × G := (b.1, b.2 + g)

/-- `(p, 0)` and `b` span an edge of a triangulated wheel. -/
def Adj (H : Finset (Fin N)) (ν : Fin N → Fin 6 → Fin N × G) (p : Fin N) (b : Fin N × G) :
    Prop :=
  (p ∈ H ∧ ∃ k, b = ν p k) ∨ (b.1 ∈ H ∧ ∃ k, (p, -b.2) = ν b.1 k) ∨
    (∃ h ∈ H, ∃ k, ∃ g : G,
      ((p, 0) = shift g (ν h k) ∧ b = shift g (ν h (k + 1))) ∨
        (b = shift g (ν h k) ∧ (p, 0) = shift g (ν h (k + 1))))

def GoodA (H : Finset (Fin N)) (ν : Fin N → Fin 6 → Fin N × G) (p : Fin N)
    (A : List (Fin N × G)) : Prop :=
  A = [] ∨ (∃ q, A = [q]) ∨ (∃ q q', A = [q, q'] ∧ q ≠ q' ∧ Adj H ν p q ∧ Adj H ν p q' ∧
    Adj H ν q.1 (q'.1, q'.2 - q.2))

inductive Valid (H : Finset (Fin N)) (ν : Fin N → Fin 6 → Fin N × G) : PList N G → Prop
  | nil : Valid H ν []
  | snoc {L p A} : Valid H ν L → p ∉ placed L → (∀ q ∈ A, q.1 ∈ placed L) → GoodA H ν p A →
      Valid H ν (L ++ [(p, A)])

def cost (L : PList N G) : ℕ := L.countP fun e => e.2.length ≠ 2

def add (L : PList N G) (p : Fin N) (A : List (Fin N × G)) : PList N G :=
  if p ∈ placed L then L else L ++ [(p, A)]

lemma placed_append (L : PList N G) (p : Fin N) (A : List (Fin N × G)) :
    placed (L ++ [(p, A)]) = placed L ++ [p] := by simp [placed]

variable {H : Finset (Fin N)} {ν : Fin N → Fin 6 → Fin N × G}

lemma add_spec {L : PList N G} (hL : Valid H ν L) (p : Fin N) (A : List (Fin N × G))
    (hA : ∀ q ∈ A, q.1 ∈ placed L) (hg : GoodA H ν p A) :
    Valid H ν (add L p A) ∧ (∀ q, q ∈ placed (add L p A) ↔ q ∈ placed L ∨ q = p) ∧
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

lemma wheel (hself : ∀ i ∈ H, ∀ k, ν i k ≠ (i, 0))
    {L : PList N G} (hL : Valid H ν L) {i : Fin N} (hi : i ∈ H) (hiP : i ∈ placed L)
    (m : Fin 6) (hm : (ν i m).1 ∈ placed L) :
    ∃ L', Valid H ν L' ∧ (∀ q ∈ placed L, q ∈ placed L') ∧ (∀ k, (ν i k).1 ∈ placed L') ∧
      cost L' ≤ cost L := by
  have key : ∀ t : ℕ, ∃ L', Valid H ν L' ∧ (∀ q ∈ placed L, q ∈ placed L') ∧
      (∀ s ≤ t, (ν i (m + (s : Fin 6))).1 ∈ placed L') ∧ cost L' ≤ cost L := by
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
      have haP : (ν i a).1 ∈ placed L1 := h3 t le_rfl
      set q : Fin N × G := (i, -(ν i (a + 1)).2) with hq
      set q' : Fin N × G := ((ν i a).1, (ν i a).2 - (ν i (a + 1)).2) with hq'
      have hne : q ≠ q' := by
        intro e
        rw [hq, hq', Prod.mk.injEq] at e
        have e2 : (ν i a).2 = 0 := by
          have := e.2
          rw [eq_sub_iff_add_eq, neg_add_cancel] at this
          exact this.symm
        exact hself i hi a (Prod.ext e.1.symm e2)
      have hg : GoodA H ν (ν i (a + 1)).1 [q, q'] := by
        refine Or.inr (Or.inr ⟨q, q', rfl, hne, ?_, ?_, ?_⟩)
        · refine Or.inr (Or.inl ⟨hi, a + 1, ?_⟩)
          rw [hq]; simp
        · refine Or.inr (Or.inr ⟨i, hi, a, -(ν i (a + 1)).2, Or.inr ⟨?_, ?_⟩⟩)
          · rw [hq']; simp [shift, sub_eq_add_neg]
          · simp [shift]
        · refine Or.inl ⟨hi, a, ?_⟩
          rw [hq, hq']
          simp
      obtain ⟨b1, b2, b3⟩ := add_spec h1 (ν i (a + 1)).1 [q, q'] (by
        intro r hr
        rcases List.mem_pair.mp hr with rfl | rfl
        · exact h2 _ hiP
        · exact haP) hg
      refine ⟨_, b1, fun r hr => (b2 r).mpr (Or.inl (h2 r hr)), fun s hs => ?_, ?_⟩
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

/-- Elimination order on a quotient: one component may have no exit, when it is everything. -/
theorem elimination (hself : ∀ i ∈ H, ∀ k, ν i k ≠ (i, 0))
    (hsym : ∀ i ∈ H, ∀ k, (ν i k).1 ∈ H → ∃ m, ν (ν i k).1 m = (i, -(ν i k).2))
    (hout : ∀ S ⊆ H, S.Nonempty → (∃ i ∈ S, ∃ k, (ν i k).1 ∉ S) ∨ S = Finset.univ) :
    ∃ L : PList N G, Valid H ν L ∧ (∀ i, i ∈ placed L) ∧
      cost L ≤ 2 * (H.filter fun i => ∃ k, (ν i k).1 ∉ H).card + (Finset.univ \ H).card + 2 := by
  classical
  set bd := H.filter fun i => ∃ k, (ν i k).1 ∉ H with hbd
  have main : ∀ n : ℕ, ∀ (L : PList N G) (C : Finset (Fin N)), (H \ C).card = n → Valid H ν L →
      C ⊆ H → (∀ i ∈ C, i ∈ placed L) → (∀ i ∈ C, ∀ k, (ν i k).1 ∈ placed L) →
      cost L ≤ 2 * (C ∩ bd).card + (if C = ∅ then 0 else 2) →
      ∃ L' : PList N G, Valid H ν L' ∧ (∀ i ∈ H, i ∈ placed L') ∧ cost L' ≤ 2 * bd.card + 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro L C hn hL hCH hCP hCw hc
      by_cases hdone : H ⊆ C
      · refine ⟨L, hL, fun i hi => hCP i (hdone hi), hc.trans (Nat.add_le_add
          (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_right)) ?_)⟩
        split <;> omega
      have step : ∀ (L' : PList N G) (j : Fin N), j ∈ H → j ∉ C → Valid H ν L' →
          (∀ q ∈ placed L, q ∈ placed L') → j ∈ placed L' → (∀ k, (ν j k).1 ∈ placed L') →
          cost L' ≤ 2 * (insert j C ∩ bd).card + 2 →
          ∃ L'' : PList N G, Valid H ν L'' ∧ (∀ i ∈ H, i ∈ placed L'') ∧
            cost L'' ≤ 2 * bd.card + 2 := by
        intro L' j hjH hjC hL' hmono hjP hjw hc'
        refine ih (H \ insert j C).card ?_ L' (insert j C) rfl hL' ?_ ?_ ?_ ?_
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
        · rw [if_neg (Finset.insert_ne_empty _ _)]; exact hc'
      have hc2 : cost L ≤ 2 * (C ∩ bd).card + 2 :=
        hc.trans (Nat.add_le_add_left (by split <;> omega) _)
      by_cases hgrow : ∃ i ∈ C, ∃ k, (ν i k).1 ∈ H ∧ (ν i k).1 ∉ C
      · obtain ⟨i, hiC, k, hjH, hjC⟩ := hgrow
        obtain ⟨m, hm⟩ := hsym i (hCH hiC) k hjH
        have hjP : (ν i k).1 ∈ placed L := hCw i hiC k
        have hmP : (ν (ν i k).1 m).1 ∈ placed L := by rw [hm]; exact hCP i hiC
        obtain ⟨L', a1, a2, a3, a4⟩ := wheel hself hL hjH hjP m hmP
        refine step L' _ hjH hjC a1 a2 (a2 _ hjP) a3 (a4.trans (hc2.trans ?_))
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Finset.card_le_card
          (Finset.inter_subset_inter (Finset.subset_insert _ _) le_rfl))) _
      · have hne : (H \ C).Nonempty := Finset.sdiff_nonempty.mpr hdone
        -- place a root at `i` and complete its wheel
        have root : ∀ i ∈ H, i ∉ C → ∃ L' : PList N G, Valid H ν L' ∧
            (∀ q ∈ placed L, q ∈ placed L') ∧ i ∈ placed L' ∧ (∀ k, (ν i k).1 ∈ placed L') ∧
            cost L' ≤ cost L + 2 := by
          intro i hiH _
          obtain ⟨b1, b2, b3⟩ := add_spec hL i [] (by simp) (Or.inl rfl)
          have hiP1 : i ∈ placed (add L i []) := (b2 i).mpr (Or.inr rfl)
          obtain ⟨c1, c2, c3⟩ := add_spec b1 (ν i 0).1 [(i, -(ν i 0).2)] (fun q hq => by
            rw [List.mem_singleton.mp hq]; exact hiP1) (Or.inr (Or.inl ⟨_, rfl⟩))
          obtain ⟨L', a1, a2, a3, a4⟩ := wheel hself c1 hiH ((c2 i).mpr (Or.inl hiP1)) 0
            ((c2 _).mpr (Or.inr rfl))
          refine ⟨L', a1, fun q hq => a2 q ((c2 q).mpr (Or.inl ((b2 q).mpr (Or.inl hq)))),
            a2 _ ((c2 i).mpr (Or.inl hiP1)), a3, ?_⟩
          have e1 : cost (add L i []) ≤ cost L + 1 := by simpa using b3
          have e2 : cost (add (add L i []) (ν i 0).1 [(i, -(ν i 0).2)]) ≤
              cost (add L i []) + 1 := by simpa using c3
          omega
        rcases hout (H \ C) Finset.sdiff_subset hne with ⟨i, hi, k, hk⟩ | huniv
        · rw [Finset.mem_sdiff] at hi
          obtain ⟨hiH, hiC⟩ := hi
          have hkH : (ν i k).1 ∉ H := by
            intro h
            have hkC : (ν i k).1 ∈ C := by
              by_contra h'
              exact hk (Finset.mem_sdiff.mpr ⟨h, h'⟩)
            obtain ⟨m, hm⟩ := hsym i hiH k h
            exact hgrow ⟨(ν i k).1, hkC, m, by rw [hm]; exact ⟨hiH, hiC⟩⟩
          have hib : i ∈ bd := Finset.mem_filter.mpr ⟨hiH, k, hkH⟩
          obtain ⟨L', a1, a2, a3, a4, a5⟩ := root i hiH hiC
          refine step L' i hiH hiC a1 a2 a3 a4 ?_
          have hcard : (insert i C ∩ bd).card = (C ∩ bd).card + 1 := by
            rw [Finset.insert_inter_of_mem hib, Finset.card_insert_of_notMem
              (fun h => hiC (Finset.mem_inter.mp h).1)]
          omega
        · have hC0 : C = ∅ := by
            refine Finset.eq_empty_of_forall_notMem fun c hc' => ?_
            have : c ∈ H \ C := huniv ▸ Finset.mem_univ c
            exact (Finset.mem_sdiff.mp this).2 hc'
          obtain ⟨i, hi⟩ := hne
          rw [Finset.mem_sdiff] at hi
          obtain ⟨L', a1, a2, a3, a4, a5⟩ := root i hi.1 hi.2
          refine step L' i hi.1 hi.2 a1 a2 a3 a4 ?_
          rw [hC0, Finset.empty_inter, Finset.card_empty, if_pos rfl] at hc
          omega
  obtain ⟨L1, h1, h2, h3⟩ := main _ [] ∅ rfl Valid.nil (Finset.empty_subset _) (by simp) (by simp)
    (Nat.zero_le _)
  have rest : ∀ l : List (Fin N), (∀ q ∈ l, q ∈ placed L1 ∨ q ∈ Finset.univ \ H) →
      ∀ (L : PList N G) (T : Finset (Fin N)), Valid H ν L → (∀ q ∈ placed L1, q ∈ placed L) →
      T ⊆ Finset.univ \ H → (∀ q ∈ T, q ∈ placed L) → cost L ≤ 2 * bd.card + 2 + T.card →
      ∃ L' : PList N G, Valid H ν L' ∧ (∀ q ∈ placed L, q ∈ placed L') ∧
        (∀ q ∈ l, q ∈ placed L') ∧ cost L' ≤ 2 * bd.card + 2 + (Finset.univ \ H).card := by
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
  refine ⟨L', a1, fun i => a3 i (Finset.mem_toList.mpr (Finset.mem_univ _)), ?_⟩
  omega

/-! ### Facts on valid orders -/

lemma Valid.mem_placed {L : PList N G} (hL : Valid H ν L) :
    ∀ e ∈ L, e.1 ∈ placed L ∧ (∀ q ∈ e.2, q.1 ∈ placed L) ∧ ∀ q ∈ e.2, q.1 ≠ e.1 := by
  induction hL with
  | nil => simp
  | snoc hL hp hA _ ih =>
    intro e he
    rw [placed_append]
    rcases List.mem_append.mp he with he | he
    · exact ⟨List.mem_append_left _ (ih e he).1,
        fun q hq => List.mem_append_left _ ((ih e he).2.1 q hq), (ih e he).2.2⟩
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨List.mem_append_right _ (by simp), fun q hq => List.mem_append_left _ (hA q hq),
        fun q hq e => hp (by have := hA q hq; rwa [e] at this)⟩

lemma Valid.good {L : PList N G} (hL : Valid H ν L) : ∀ e ∈ L, GoodA H ν e.1 e.2 := by
  induction hL with
  | nil => simp
  | snoc _ _ _ hg ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · rw [List.mem_singleton] at he
      subst he; exact hg

lemma Valid.nodup {L : PList N G} (hL : Valid H ν L) : (placed L).Nodup := by
  induction hL with
  | nil => simp [placed]
  | snoc _ hp _ _ ih =>
    rw [placed_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun a ha b hb e => hp ?_⟩
    rw [List.mem_singleton] at hb
    rw [← hb, ← e]; exact ha

/-- The lifted pairs used by an order are distinct. -/
lemma Valid.sum_le {L : PList N G} (hL : Valid H ν L) (w : Fin N → Fin N × G → ℝ)
    (W : Fin N → Fin N → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (hwW : ∀ (p : Fin N) (A : Finset (Fin N × G)) (S : Finset (Fin N)),
      (∀ b ∈ A, b.1 ∈ S) → (∀ b ∈ A, b.1 ≠ p) → ∑ b ∈ A, w p b ≤ ∑ j ∈ S, W p j) :
    (L.map fun e => if e.2.length = 2 then (e.2.map (w e.1)).sum else 0).sum ≤
      (∑ i ∈ (placed L).toFinset, ∑ j ∈ (placed L).toFinset, W i j) / 2 := by
  induction hL with
  | nil => simp [placed]
  | @snoc L p A hL hp hA hg ih =>
    have hpf : p ∉ (placed L).toFinset := by rwa [List.mem_toFinset]
    have hS : (placed (L ++ [(p, A)])).toFinset = insert p (placed L).toFinset := by
      rw [placed_append, List.toFinset_append]
      simp [Finset.union_comm]
    have hnew : (if A.length = 2 then (A.map (w p)).sum else 0) ≤
        ∑ j ∈ (placed L).toFinset, W p j := by
      have h0 : 0 ≤ ∑ j ∈ (placed L).toFinset, W p j := Finset.sum_nonneg fun _ _ => hW _ _
      split
      swap
      · exact h0
      rename_i h2
      rcases hg with h | ⟨q, h⟩ | ⟨q, q', h, hne, _⟩
      · rw [h] at h2; simp at h2
      · rw [h] at h2; simp at h2
      · have e : (A.map (w p)).sum = ∑ b ∈ ({q, q'} : Finset (Fin N × G)), w p b := by
          rw [h, Finset.sum_pair hne]; simp
        rw [e]
        have hmem : ∀ b ∈ ({q, q'} : Finset (Fin N × G)), b ∈ A := by
          intro b hb
          rw [h]
          rcases Finset.mem_insert.mp hb with rfl | hb
          · simp
          · rw [Finset.mem_singleton.mp hb]; simp
        refine hwW p _ _ (fun b hb => List.mem_toFinset.mpr (hA b (hmem b hb))) fun b hb e => ?_
        exact hp (by have := hA b (hmem b hb); rwa [e] at this)
    have hbig : (∑ i ∈ (placed L).toFinset, ∑ j ∈ (placed L).toFinset, W i j) +
        2 * ∑ j ∈ (placed L).toFinset, W p j ≤
        ∑ i ∈ insert p (placed L).toFinset, ∑ j ∈ insert p (placed L).toFinset, W i j := by
      rw [Finset.sum_insert hpf, Finset.sum_insert hpf]
      simp only [Finset.sum_insert hpf, Finset.sum_add_distrib]
      have : ∑ i ∈ (placed L).toFinset, W i p = ∑ j ∈ (placed L).toFinset, W p j :=
        Finset.sum_congr rfl fun i _ => hs _ _
      rw [this]
      linarith [hW p p]
    rw [List.map_append, List.sum_append, hS]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith

/-! ### Iterated integration -/

section Iterate

variable {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]

lemma measurable_prod_list (g : Fin N × List (Fin N × G) → (Fin N → α) → ℝ≥0∞)
    (hg : ∀ e, Measurable (g e)) (L : PList N G) :
    Measurable fun x => (L.map fun e => g e x).prod := by
  induction L with
  | nil => simp
  | cons e L ih => simpa using (hg e).fun_mul ih

lemma iterate {L : PList N G} (hL : Valid H ν L)
    (g : Fin N × List (Fin N × G) → (Fin N → α) → ℝ≥0∞) (hg : ∀ e, Measurable (g e))
    (hdep : ∀ e x y, x e.1 = y e.1 → (∀ q ∈ e.2, x q.1 = y q.1) → g e x = g e y)
    (c : Fin N × List (Fin N × G) → ℝ≥0∞)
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
      · have h1 := (hL.mem_placed e he).2.1 q hq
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

lemma lintegral_prod_le {L : PList N G} (hL : Valid H ν L) (hall : ∀ i, i ∈ placed L)
    (g : Fin N × List (Fin N × G) → (Fin N → α) → ℝ≥0∞) (hg : ∀ e, Measurable (g e))
    (hdep : ∀ e x y, x e.1 = y e.1 → (∀ q ∈ e.2, x q.1 = y q.1) → g e x = g e y)
    (c : Fin N × List (Fin N × G) → ℝ≥0∞)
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

end LJ.Local.Per
