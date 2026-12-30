import LJ.Statement
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Orders of location (Lemma 9.2), for all boundary conditions

A label is a movable particle `some j` or a frozen point `none`, together with an offset in the
plane; its position in the configuration `x` is `x j + v`, respectively `v`.  For free and frozen
boundaries the offsets of movable labels vanish; for periodic ones they are periods.
`exists_order` is the order of location of the paper: apart from few exceptions every movable
particle is located by two bonds to points that have already been located.
-/

open MeasureTheory
open scoped ENNReal
open Fin.NatCast

namespace LJ.Local

open LJ

variable {N : ℕ}

/-- Labels of the points of a configuration. -/
abbrev Lb (N : ℕ) := Option (Fin N) × Plane

/-- Movable particles with the labels they are attached to, in the order of location. -/
abbrev OL (N : ℕ) := List (Fin N × List (Lb N))

/-- The particles located by `L`. -/
def plc (L : OL N) : List (Fin N) := L.map Prod.fst

/-- The label `q` refers to a frozen point or to a located particle. -/
def Loc (L : OL N) (q : Lb N) : Prop := ∀ j, q.1 = some j → j ∈ plc L

/-- The label `q` seen from the particle of `r`. -/
def rel (r q : Lb N) : Lb N := (q.1, q.2 - r.2)

/-- The label of the particle `i` itself. -/
def bs (i : Fin N) : Lb N := (some i, 0)

lemma Loc.rel {L : OL N} {q : Lb N} (h : Loc L q) (r : Lb N) : Loc L (LJ.Local.rel r q) := h

lemma loc_bs {L : OL N} {i : Fin N} : Loc L (bs i) ↔ i ∈ plc L :=
  ⟨fun h => h i rfl, fun h j e => by
    have : i = j := Option.some_injective _ e
    rwa [← this]⟩

/-- Admissible attachments: none, one bond, or two bonds to neighbouring points. -/
inductive GA (B : Fin N → Lb N → Prop) (E : Lb N → Lb N → Prop) (p : Fin N) : List (Lb N) → Prop
  | nil : GA B E p []
  | one {q} : B p q → GA B E p [q]
  | two {q q'} : q ≠ q' → B p q → B p q' → E q q' → GA B E p [q, q']

/-- Orders of location. -/
inductive Vd (B : Fin N → Lb N → Prop) (E : Lb N → Lb N → Prop) : OL N → Prop
  | nil : Vd B E []
  | snoc {L p A} : Vd B E L → p ∉ plc L → (∀ q ∈ A, Loc L q) → GA B E p A →
      Vd B E (L ++ [(p, A)])

/-- The number of particles with exactly `k` attachments. -/
def nk (k : ℕ) (L : OL N) : ℕ := L.countP fun e => e.2.length = k

/-- Locate `p` unless this has been done. -/
def addl (L : OL N) (p : Fin N) (A : List (Lb N)) : OL N :=
  if p ∈ plc L then L else L ++ [(p, A)]

lemma plc_append (L : OL N) (p : Fin N) (A : List (Lb N)) :
    plc (L ++ [(p, A)]) = plc L ++ [p] := by simp [plc]

variable {B : Fin N → Lb N → Prop} {E : Lb N → Lb N → Prop}

lemma addl_spec {L : OL N} (hL : Vd B E L) (p : Fin N) (A : List (Lb N))
    (hA : ∀ q ∈ A, Loc L q) (hg : GA B E p A) :
    Vd B E (addl L p A) ∧ (∀ q, q ∈ plc (addl L p A) ↔ q ∈ plc L ∨ q = p) ∧
      ∀ k, nk k (addl L p A) ≤ nk k L + (if A.length = k then 1 else 0) := by
  unfold addl
  split
  · rename_i h
    refine ⟨hL, fun q => ⟨Or.inl, fun hq => ?_⟩, fun k => Nat.le_add_right _ _⟩
    rcases hq with hq | hq
    · exact hq
    · rwa [hq]
  · rename_i h
    refine ⟨Vd.snoc hL h hA hg, fun q => ?_, fun k => ?_⟩
    · rw [plc_append, List.mem_append, List.mem_singleton]
    · unfold nk
      rw [List.countP_append]
      by_cases h2 : A.length = k <;> simp [h2]

/-- What the order of location uses about the hexagons around the particles of `H`. -/
structure Wheels (B : Fin N → Lb N → Prop) (E : Lb N → Lb N → Prop) (H : Finset (Fin N))
    (ν : Fin N → Fin 6 → Lb N) : Prop where
  ne1 : ∀ i ∈ H, ∀ k, ν i k ≠ ν i (k + 1)
  ne0 : ∀ i ∈ H, ∀ k, ν i k ≠ bs i
  b0 : ∀ i ∈ H, ∀ k, B i (ν i k)
  b1 : ∀ i ∈ H, ∀ k p, (ν i k).1 = some p → B p (rel (ν i k) (bs i))
  b2 : ∀ i ∈ H, ∀ k p, (ν i (k + 1)).1 = some p → B p (rel (ν i (k + 1)) (ν i k))
  e0 : ∀ i ∈ H, ∀ k, E (ν i k) (ν i (k + 1))
  e1 : ∀ i ∈ H, ∀ k r, E (rel r (bs i)) (rel r (ν i k))
  sym : ∀ i ∈ H, ∀ j ∈ H, ∀ k, (ν i k).1 = some j → ∃ m, (ν j m).1 = some i

variable {H : Finset (Fin N)} {ν : Fin N → Fin 6 → Lb N}

/-- Going around a wheel from a located spoke uses two bonds for each new particle. -/
lemma Wheels.around (w : Wheels B E H ν) {L : OL N} (hL : Vd B E L) {i : Fin N} (hi : i ∈ H)
    (hiP : i ∈ plc L) (m : Fin 6) (hm : Loc L (ν i m)) :
    ∃ L', Vd B E L' ∧ (∀ q ∈ plc L, q ∈ plc L') ∧ (∀ k, Loc L' (ν i k)) ∧
      ∀ k, k ≠ 2 → nk k L' ≤ nk k L := by
  have key : ∀ t : ℕ, ∃ L', Vd B E L' ∧ (∀ q ∈ plc L, q ∈ plc L') ∧
      (∀ s ≤ t, Loc L' (ν i (m + (s : Fin 6)))) ∧ ∀ k, k ≠ 2 → nk k L' ≤ nk k L := by
    intro t
    induction t with
    | zero =>
      refine ⟨L, hL, fun _ h => h, fun s hs => ?_, fun _ _ => le_rfl⟩
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      simpa using hm
    | succ t ih =>
      obtain ⟨L1, h1, h2, h3, h4⟩ := ih
      set a := m + (t : Fin 6) with ha
      have hsucc : m + ((t + 1 : ℕ) : Fin 6) = a + 1 := by
        rw [ha, Nat.cast_add, Nat.cast_one, add_assoc]
      have haP : Loc L1 (ν i a) := h3 t le_rfl
      rcases hp : (ν i (a + 1)).1 with _ | p
      · refine ⟨L1, h1, h2, fun s hs => ?_, h4⟩
        rcases Nat.of_le_succ hs with hs | hs
        · exact h3 s hs
        · rw [hs, hsucc]; intro j hj; rw [hp] at hj; exact absurd hj (by simp)
      · have hg : GA B E p [rel (ν i (a + 1)) (bs i), rel (ν i (a + 1)) (ν i a)] := by
          refine GA.two (fun e => w.ne0 i hi a ?_) (w.b1 i hi _ p hp) (w.b2 i hi _ p hp)
            (w.e1 i hi _ _)
          have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          exact Prod.ext e1.symm (sub_left_injective e2).symm
        obtain ⟨b1, b2, b3⟩ := addl_spec h1 p _ (by
          intro q hq
          rcases List.mem_pair.mp hq with rfl | rfl
          · exact (loc_bs.mpr (h2 _ hiP)).rel _
          · exact haP.rel _) hg
        refine ⟨_, b1, fun q hq => (b2 q).mpr (Or.inl (h2 q hq)), fun s hs => ?_, fun k hk => ?_⟩
        · rcases Nat.of_le_succ hs with hs | hs
          · exact fun j hj => (b2 _).mpr (Or.inl (h3 s hs j hj))
          · rw [hs, hsucc]
            intro j hj
            rw [hp] at hj
            exact (b2 _).mpr (Or.inr (Option.some_injective _ hj).symm)
        · have := b3 k
          rw [if_neg (by simpa using hk.symm), add_zero] at this
          exact this.trans (h4 k hk)
  obtain ⟨L', h1, h2, h3, h4⟩ := key 5
  refine ⟨L', h1, h2, fun k => ?_, h4⟩
  have : ∀ k m : Fin 6, ∃ s : ℕ, s ≤ 5 ∧ m + (s : Fin 6) = k := by
    intro k m
    refine ⟨(k - m).val, Nat.lt_succ_iff.mp (k - m).isLt, ?_⟩
    rw [Fin.cast_val_eq_self, add_sub_cancel]
  obtain ⟨s, hs, e⟩ := this k m
  rw [← e]; exact h3 s hs

/-- A new component started at a root `i`: one free particle and at most one single bond. -/
lemma Wheels.root (w : Wheels B E H ν) {L : OL N} (hL : Vd B E L) {i : Fin N} (hi : i ∈ H) :
    ∃ L', Vd B E L' ∧ (∀ q ∈ plc L, q ∈ plc L') ∧ i ∈ plc L' ∧ (∀ k, Loc L' (ν i k)) ∧
      nk 0 L' ≤ nk 0 L + 1 ∧ nk 1 L' ≤ nk 1 L + 1 := by
  obtain ⟨b1, b2, b3⟩ := addl_spec hL i [] (by simp) GA.nil
  have hiP1 : i ∈ plc (addl L i []) := (b2 i).mpr (Or.inr rfl)
  have c0 : nk 0 (addl L i []) ≤ nk 0 L + 1 := by simpa using b3 0
  have c1 : nk 1 (addl L i []) ≤ nk 1 L := by simpa using b3 1
  have hmono : ∀ q ∈ plc L, q ∈ plc (addl L i []) := fun q hq => (b2 q).mpr (Or.inl hq)
  rcases hp : (ν i 0).1 with _ | p
  · obtain ⟨L', a1, a2, a3, a4⟩ := w.around b1 hi hiP1 0
      (fun j hj => by rw [hp] at hj; exact absurd hj (by simp))
    refine ⟨L', a1, fun q hq => a2 q (hmono q hq), a2 _ hiP1, a3, (a4 0 (by norm_num)).trans c0, ?_⟩
    exact ((a4 1 (by norm_num)).trans c1).trans (Nat.le_succ _)
  · obtain ⟨d1, d2, d3⟩ := addl_spec b1 p [rel (ν i 0) (bs i)] (fun q hq => by
      rw [List.mem_singleton.mp hq]; exact (loc_bs.mpr hiP1).rel _)
      (GA.one (w.b1 i hi 0 p hp))
    have e0 : nk 0 (addl (addl L i []) p [rel (ν i 0) (bs i)]) ≤ nk 0 (addl L i []) := by
      simpa using d3 0
    have e1 : nk 1 (addl (addl L i []) p [rel (ν i 0) (bs i)]) ≤ nk 1 (addl L i []) + 1 := by
      simpa using d3 1
    have hiP2 := (d2 i).mpr (Or.inl hiP1)
    obtain ⟨L', a1, a2, a3, a4⟩ := w.around d1 hi hiP2 0 (fun j hj => by
      rw [hp] at hj
      exact (d2 _).mpr (Or.inr (Option.some_injective _ hj).symm))
    refine ⟨L', a1, fun q hq => a2 q ((d2 q).mpr (Or.inl (hmono q hq))), a2 _ hiP2, a3, ?_, ?_⟩
    · exact ((a4 0 (by norm_num)).trans e0).trans c0
    · exact ((a4 1 (by norm_num)).trans e1).trans (Nat.add_le_add_right c1 1)

/-- A new component started at a particle with two neighbouring frozen neighbours. -/
lemma Wheels.frozenRoot (w : Wheels B E H ν) {L : OL N} (hL : Vd B E L) {i : Fin N} (hi : i ∈ H)
    {k : Fin 6} (h1 : (ν i k).1 = none) (h2 : (ν i (k + 1)).1 = none) :
    ∃ L', Vd B E L' ∧ (∀ q ∈ plc L, q ∈ plc L') ∧ i ∈ plc L' ∧ (∀ k, Loc L' (ν i k)) ∧
      nk 0 L' ≤ nk 0 L ∧ nk 1 L' ≤ nk 1 L := by
  have hn : ∀ L : OL N, ∀ q : Lb N, q.1 = none → Loc L q := fun L q hq j hj => by
    rw [hq] at hj; exact absurd hj (by simp)
  obtain ⟨b1, b2, b3⟩ := addl_spec hL i [ν i k, ν i (k + 1)] (fun q hq => by
    rcases List.mem_pair.mp hq with rfl | rfl
    · exact hn _ _ h1
    · exact hn _ _ h2) (GA.two (w.ne1 i hi k) (w.b0 i hi k) (w.b0 i hi _) (w.e0 i hi k))
  have c0 : nk 0 (addl L i [ν i k, ν i (k + 1)]) ≤ nk 0 L := by simpa using b3 0
  have c1 : nk 1 (addl L i [ν i k, ν i (k + 1)]) ≤ nk 1 L := by simpa using b3 1
  have hiP := (b2 i).mpr (Or.inr rfl)
  obtain ⟨L', a1, a2, a3, a4⟩ := w.around b1 hi hiP k (hn _ _ h1)
  exact ⟨L', a1, fun q hq => a2 q ((b2 q).mpr (Or.inl hq)), a2 _ hiP, a3,
    (a4 0 (by norm_num)).trans c0, (a4 1 (by norm_num)).trans c1⟩

open Classical in
/-- Particles of `H` with a movable neighbour outside `H`. -/
noncomputable def bdy (H : Finset (Fin N)) (ν : Fin N → Fin 6 → Lb N) : Finset (Fin N) :=
  H.filter fun i => ∃ k j, (ν i k).1 = some j ∧ j ∉ H

open Classical in
/-- The order of location.  `e = 1` allows one component without exit (the whole torus). -/
theorem exists_order (w : Wheels B E H ν) (e : ℕ)
    (hout : ∀ S ⊆ H, S.Nonempty →
      (∃ i ∈ S, ∃ k, (ν i k).1 = none ∧ (ν i (k + 1)).1 = none) ∨
      (∃ i ∈ S, ∃ k j, (ν i k).1 = some j ∧ j ∉ S) ∨ (S = Finset.univ ∧ 1 ≤ e)) :
    ∃ L : OL N, Vd B E L ∧ (∀ i, i ∈ plc L) ∧
      nk 0 L ≤ (bdy H ν).card + e + (Finset.univ \ H).card ∧ nk 1 L ≤ (bdy H ν).card + e := by
  set bd := bdy H ν with hbd
  have main : ∀ n : ℕ, ∀ (L : OL N) (C : Finset (Fin N)), (H \ C).card = n → Vd B E L →
      C ⊆ H → (∀ i ∈ C, i ∈ plc L) → (∀ i ∈ C, ∀ k, Loc L (ν i k)) →
      nk 0 L ≤ (C ∩ bd).card + (if C = ∅ then 0 else e) →
      nk 1 L ≤ (C ∩ bd).card + (if C = ∅ then 0 else e) →
      ∃ L' : OL N, Vd B E L' ∧ (∀ i ∈ H, i ∈ plc L') ∧ nk 0 L' ≤ bd.card + e ∧
        nk 1 L' ≤ bd.card + e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro L C hn hL hCH hCP hCw hc0 hc1
      have hle : ∀ C : Finset (Fin N), (C ∩ bd).card + (if C = ∅ then 0 else e) ≤ bd.card + e := by
        intro C
        refine Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) ?_
        split
        · exact Nat.zero_le _
        · exact le_rfl
      by_cases hdone : H ⊆ C
      · exact ⟨L, hL, fun i hi => hCP i (hdone hi), hc0.trans (hle C), hc1.trans (hle C)⟩
      have step : ∀ (L' : OL N) (j : Fin N), j ∈ H → j ∉ C → Vd B E L' →
          (∀ q ∈ plc L, q ∈ plc L') → j ∈ plc L' → (∀ k, Loc L' (ν j k)) →
          nk 0 L' ≤ (insert j C ∩ bd).card + e →
          nk 1 L' ≤ (insert j C ∩ bd).card + e →
          ∃ L'' : OL N, Vd B E L'' ∧ (∀ i ∈ H, i ∈ plc L'') ∧ nk 0 L'' ≤ bd.card + e ∧
            nk 1 L'' ≤ bd.card + e := by
        intro L' j hjH hjC hL' hmono hjP hjw hc0' hc1'
        have hne : insert j C ≠ ∅ := Finset.insert_ne_empty _ _
        refine ih (H \ insert j C).card ?_ L' (insert j C) rfl hL' ?_ ?_ ?_
          (by rwa [if_neg hne]) (by rwa [if_neg hne])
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
          · exact fun l hl => hmono _ (hCw i hi k l hl)
      have hsub : ∀ j, (C ∩ bd).card ≤ (insert j C ∩ bd).card := fun j => Finset.card_le_card
        (Finset.inter_subset_inter (Finset.subset_insert _ _) le_rfl)
      have hite : (if C = ∅ then 0 else e) ≤ e := by
        split
        · exact Nat.zero_le _
        · exact le_rfl
      have hgo : ∀ j, (C ∩ bd).card + (if C = ∅ then 0 else e) ≤ (insert j C ∩ bd).card + e :=
        fun j => Nat.add_le_add (hsub j) hite
      by_cases hgrow : ∃ i ∈ C, ∃ k j, (ν i k).1 = some j ∧ j ∈ H ∧ j ∉ C
      · obtain ⟨i, hiC, k, j, hk, hjH, hjC⟩ := hgrow
        obtain ⟨m, hm⟩ := w.sym i (hCH hiC) j hjH k hk
        have hjP : j ∈ plc L := hCw i hiC k j hk
        have hmP : Loc L (ν j m) := fun l hl => by
          rw [hm] at hl
          rw [← Option.some_injective _ hl]; exact hCP i hiC
        obtain ⟨L', a1, a2, a3, a4⟩ := w.around hL hjH hjP m hmP
        exact step L' j hjH hjC a1 a2 (a2 _ hjP) a3
          (((a4 0 (by norm_num)).trans hc0).trans (hgo j))
          (((a4 1 (by norm_num)).trans hc1).trans (hgo j))
      · have hne : (H \ C).Nonempty := Finset.sdiff_nonempty.mpr hdone
        rcases hout (H \ C) Finset.sdiff_subset hne with
          ⟨i, hi, k, h1, h2⟩ | ⟨i, hi, k, j, hk, hj⟩ | ⟨hS, he⟩
        · obtain ⟨hiH, hiC⟩ := Finset.mem_sdiff.mp hi
          obtain ⟨L', a1, a2, a3, a4, a5, a6⟩ := w.frozenRoot hL hiH h1 h2
          exact step L' i hiH hiC a1 a2 a3 a4 ((a5.trans hc0).trans (hgo i))
            ((a6.trans hc1).trans (hgo i))
        · obtain ⟨hiH, hiC⟩ := Finset.mem_sdiff.mp hi
          have hjH : j ∉ H := by
            intro h
            have hjC : j ∈ C := by
              by_contra h'
              exact hj (Finset.mem_sdiff.mpr ⟨h, h'⟩)
            obtain ⟨m, hm⟩ := w.sym i hiH j h k hk
            exact hgrow ⟨j, hjC, m, i, hm, hiH, hiC⟩
          have hib : i ∈ bd := Finset.mem_filter.mpr ⟨hiH, k, j, hk, hjH⟩
          have hcard : (insert i C ∩ bd).card = (C ∩ bd).card + 1 := by
            rw [Finset.insert_inter_of_mem hib, Finset.card_insert_of_notMem
              (fun h => hiC (Finset.mem_inter.mp h).1)]
          obtain ⟨L', a1, a2, a3, a4, a5, a6⟩ := w.root hL hiH
          exact step L' i hiH hiC a1 a2 a3 a4 (by omega) (by omega)
        · obtain ⟨i, hi⟩ := hne
          obtain ⟨hiH, hiC⟩ := Finset.mem_sdiff.mp hi
          have hC : C = ∅ := by
            refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
            have : j ∈ H \ C := by rw [hS]; exact Finset.mem_univ _
            exact (Finset.mem_sdiff.mp this).2 hj
          obtain ⟨L', a1, a2, a3, a4, a5, a6⟩ := w.root hL hiH
          rw [if_pos hC] at hc0 hc1
          have := hsub i
          exact step L' i hiH hiC a1 a2 a3 a4 (by omega) (by omega)
  have z0 : ∀ k, nk k ([] : OL N) = 0 := fun k => rfl
  obtain ⟨L1, h1, h2, h3, h4⟩ := main _ [] ∅ rfl Vd.nil (Finset.empty_subset _) (by simp) (by simp)
    (by rw [z0]; exact Nat.zero_le _) (by rw [z0]; exact Nat.zero_le _)
  have rest : ∀ l : List (Fin N), ∀ (L : OL N) (T : Finset (Fin N)), Vd B E L →
      (∀ q ∈ plc L1, q ∈ plc L) → T ⊆ Finset.univ \ H → (∀ q ∈ T, q ∈ plc L) →
      nk 0 L ≤ bd.card + e + T.card → nk 1 L ≤ bd.card + e →
      ∃ L' : OL N, Vd B E L' ∧ (∀ q ∈ plc L, q ∈ plc L') ∧ (∀ q ∈ l, q ∈ plc L') ∧
        nk 0 L' ≤ bd.card + e + (Finset.univ \ H).card ∧ nk 1 L' ≤ bd.card + e := by
    intro l
    induction l with
    | nil =>
      intro L T hL _ hT _ hc0 hc1
      exact ⟨L, hL, fun _ h => h, by simp,
        hc0.trans (Nat.add_le_add_left (Finset.card_le_card hT) _), hc1⟩
    | cons p l ih =>
      intro L T hL h1' hT hTP hc0 hc1
      by_cases hp : p ∈ plc L
      · obtain ⟨L', a1, a2, a3, a4, a5⟩ := ih L T hL h1' hT hTP hc0 hc1
        refine ⟨L', a1, a2, fun q hq => ?_, a4, a5⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact a2 _ hp
        · exact a3 q hq
      · have hpH : p ∈ Finset.univ \ H := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hp (h1' p (h2 p h))⟩
        obtain ⟨b1, b2, b3⟩ := addl_spec hL p [] (by simp) GA.nil
        have hpT : p ∉ T := fun h => hp (hTP p h)
        have c0 : nk 0 (addl L p []) ≤ nk 0 L + 1 := by simpa using b3 0
        have c1 : nk 1 (addl L p []) ≤ nk 1 L := by simpa using b3 1
        obtain ⟨L', a1, a2, a3, a4, a5⟩ := ih (addl L p []) (insert p T) b1
          (fun q hq => (b2 q).mpr (Or.inl (h1' q hq))) (Finset.insert_subset hpH hT)
          (fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact (b2 _).mpr (Or.inr rfl)
            · exact (b2 _).mpr (Or.inl (hTP q hq)))
          (by rw [Finset.card_insert_of_notMem hpT]; omega) (c1.trans hc1)
        refine ⟨L', a1, fun q hq => a2 q ((b2 q).mpr (Or.inl hq)), fun q hq => ?_, a4, a5⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact a2 _ ((b2 _).mpr (Or.inr rfl))
        · exact a3 q hq
  obtain ⟨L', a1, a2, a3, a4, a5⟩ := rest (Finset.univ : Finset (Fin N)).toList
    L1 ∅ h1 (fun _ h => h) (Finset.empty_subset _) (by simp) (by simpa using h3) h4
  exact ⟨L', a1, fun i => a3 i (Finset.mem_toList.mpr (Finset.mem_univ _)), a4, a5⟩

/-! ### Facts on orders of location -/

lemma GA.length_le {p : Fin N} {A : List (Lb N)} (h : GA B E p A) : A.length ≤ 2 := by
  cases h <;> simp

lemma GA.bond {p : Fin N} {A : List (Lb N)} (h : GA B E p A) : ∀ q ∈ A, B p q := by
  cases h with
  | nil => simp
  | one h => intro q hq; rwa [List.mem_singleton.mp hq]
  | two _ h1 h2 _ => intro q hq; rcases List.mem_pair.mp hq with rfl | rfl <;> assumption

lemma GA.nodup {p : Fin N} {A : List (Lb N)} (h : GA B E p A) : A.Nodup := by
  cases h with
  | nil => exact List.nodup_nil
  | one _ => exact List.nodup_singleton _
  | two h _ _ _ => exact List.nodup_cons.mpr ⟨by simpa using h, List.nodup_singleton _⟩

lemma GA.mono {B' : Fin N → Lb N → Prop} {E' : Lb N → Lb N → Prop} (hB : ∀ p q, B p q → B' p q)
    (hE : ∀ q q', E q q' → E' q q') {p : Fin N} {A : List (Lb N)} (h : GA B E p A) :
    GA B' E' p A := by
  cases h with
  | nil => exact GA.nil
  | one h => exact GA.one (hB _ _ h)
  | two h h1 h2 h3 => exact GA.two h (hB _ _ h1) (hB _ _ h2) (hE _ _ h3)

lemma Vd.mono {B' : Fin N → Lb N → Prop} {E' : Lb N → Lb N → Prop} (hB : ∀ p q, B p q → B' p q)
    (hE : ∀ q q', E q q' → E' q q') {L : OL N} (h : Vd B E L) : Vd B' E' L := by
  induction h with
  | nil => exact Vd.nil
  | snoc _ h1 h2 h3 ih => exact Vd.snoc ih h1 h2 (h3.mono hB hE)

lemma Vd.good {L : OL N} (hL : Vd B E L) : ∀ e ∈ L, GA B E e.1 e.2 := by
  induction hL with
  | nil => simp
  | snoc _ _ _ hg ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · rw [List.mem_singleton] at he
      subst he; exact hg

lemma Vd.mem_plc {L : OL N} (hL : Vd B E L) : ∀ e ∈ L, e.1 ∈ plc L ∧ ∀ q ∈ e.2, Loc L q := by
  induction hL with
  | nil => simp
  | @snoc L p A hL hp hA _ ih =>
    intro e he
    have hm : ∀ q, Loc L q → Loc (L ++ [(p, A)]) q := fun q h j hj => by
      rw [plc_append]; exact List.mem_append_left _ (h j hj)
    rcases List.mem_append.mp he with he | he
    · refine ⟨?_, fun q hq => hm q ((ih e he).2 q hq)⟩
      rw [plc_append]; exact List.mem_append_left _ (ih e he).1
    · rw [List.mem_singleton] at he
      subst he
      refine ⟨?_, fun q hq => hm q (hA q hq)⟩
      rw [plc_append]; exact List.mem_append_right _ (by simp)

lemma Vd.not_self {L : OL N} (hL : Vd B E L) : ∀ e ∈ L, ∀ q ∈ e.2, q.1 ≠ some e.1 := by
  induction hL with
  | nil => simp
  | snoc _ hp hA _ ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · rw [List.mem_singleton] at he
      subst he
      exact fun q hq h => hp (hA q hq _ h)

lemma Vd.nodup {L : OL N} (hL : Vd B E L) : (plc L).Nodup := by
  induction hL with
  | nil => simp [plc]
  | snoc _ hp _ _ ih =>
    rw [plc_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun a ha b hb e => hp ?_⟩
    rw [List.mem_singleton] at hb
    rw [← hb, ← e]; exact ha

lemma nk_cons (k : ℕ) (e : Fin N × List (Lb N)) (L : OL N) :
    nk k (e :: L) = nk k L + if e.2.length = k then 1 else 0 := by
  unfold nk
  rw [List.countP_cons]
  by_cases h : e.2.length = k
  · rw [if_pos h, if_pos (by simpa using h)]
  · rw [if_neg h, if_neg (by simpa using h)]

lemma Vd.length_eq {L : OL N} (hL : Vd B E L) (hall : ∀ i, i ∈ plc L) :
    nk 0 L + nk 1 L + nk 2 L = N := by
  have h1 : L.length = N := by
    have h1 : (plc L).toFinset = Finset.univ := by ext i; simp [hall i]
    have h2 := List.toFinset_card_of_nodup hL.nodup
    rw [h1, Finset.card_univ, Fintype.card_fin, plc, List.length_map] at h2
    exact h2.symm
  have h2 : ∀ L : OL N, (∀ e ∈ L, e.2.length ≤ 2) → nk 0 L + nk 1 L + nk 2 L = L.length := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons e L ih =>
      intro h
      have h3 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
      have h4 := h e (by simp)
      rw [nk_cons, nk_cons, nk_cons, List.length_cons]
      split_ifs <;> omega
  rw [h2 L fun e he => (hL.good e he).length_le, h1]

/-! ### Iterated integration along an order -/

section Iterate

variable {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]

lemma measurable_prodL (g : Fin N × List (Lb N) → (Fin N → α) → ℝ≥0∞)
    (hg : ∀ e, Measurable (g e)) (L : OL N) : Measurable fun x => (L.map fun e => g e x).prod := by
  induction L with
  | nil => simp
  | cons e L ih => simpa using (hg e).fun_mul ih

lemma lmarg_mul_const (s : Finset (Fin N)) (f : (Fin N → α) → ℝ≥0∞) (hf : Measurable f)
    (c : ℝ≥0∞) (x : Fin N → α) :
    (∫⋯∫⁻_s, fun y => f y * c ∂(fun _ => volume)) x =
      (∫⋯∫⁻_s, f ∂(fun _ => volume)) x * c := by
  unfold lmarginal
  exact lintegral_mul_const c (hf.comp measurable_updateFinset)

lemma Vd.iterate {L : OL N} (hL : Vd B E L) (g : Fin N × List (Lb N) → (Fin N → α) → ℝ≥0∞)
    (hg : ∀ e, Measurable (g e))
    (hdep : ∀ e x y, x e.1 = y e.1 → (∀ q ∈ e.2, ∀ j, q.1 = some j → x j = y j) → g e x = g e y)
    (c : Fin N × List (Lb N) → ℝ≥0∞)
    (hc : ∀ e ∈ L, ∀ x : Fin N → α, ∫⁻ t, g e (Function.update x e.1 t) ≤ c e)
    (x : Fin N → α) :
    (∫⋯∫⁻_(plc L).toFinset, fun y => (L.map fun e => g e y).prod ∂(fun _ => volume)) x ≤
      (L.map c).prod := by
  induction hL generalizing x with
  | nil => simp [plc]
  | @snoc L p A hL hp hA _ ih =>
    have hpf : p ∉ (plc L).toFinset := by rwa [List.mem_toFinset]
    have hS : (plc (L ++ [(p, A)])).toFinset = insert p (plc L).toFinset := by
      rw [plc_append, List.toFinset_append]
      simp [Finset.union_comm]
    set P : (Fin N → α) → ℝ≥0∞ := fun y => (L.map fun e => g e y).prod with hP
    have hPm : Measurable P := measurable_prodL g hg L
    have hprod : (fun y => ((L ++ [(p, A)]).map fun e => g e y).prod) =
        fun y => P y * g (p, A) y := by
      funext y; simp [hP]
    have hPup : ∀ y t, P (Function.update y p t) = P y := by
      intro y t
      simp only [hP]
      congr 1
      refine List.map_congr_left fun e he => hdep e _ _ ?_ fun q hq j hj => ?_
      · have h1 := (hL.mem_plc e he).1
        exact Function.update_of_ne (fun h => hp (by rw [← h]; exact h1)) _ _
      · have h1 := (hL.mem_plc e he).2 q hq j hj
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
    rw [lmarg_mul_const _ _ hPm]
    have := ih (fun e he => hc e (List.mem_append_left _ he)) x
    refine (mul_le_mul_left this _).trans (le_of_eq ?_)
    simp

theorem Vd.lintegral_le {L : OL N} (hL : Vd B E L) (hall : ∀ i, i ∈ plc L)
    (g : Fin N × List (Lb N) → (Fin N → α) → ℝ≥0∞) (hg : ∀ e, Measurable (g e))
    (hdep : ∀ e x y, x e.1 = y e.1 → (∀ q ∈ e.2, ∀ j, q.1 = some j → x j = y j) → g e x = g e y)
    (c : Fin N × List (Lb N) → ℝ≥0∞)
    (hc : ∀ e ∈ L, ∀ x : Fin N → α, ∫⁻ t, g e (Function.update x e.1 t) ≤ c e) [Nonempty α] :
    ∫⁻ x : Fin N → α, (L.map fun e => g e x).prod ≤ (L.map c).prod := by
  have huniv : (plc L).toFinset = Finset.univ := by
    ext i; simp [hall i]
  have x0 : Fin N → α := fun _ => Classical.arbitrary α
  have := hL.iterate g hg hdep c hc x0
  rw [huniv, lmarginal_univ] at this
  exact this

end Iterate

end LJ.Local
