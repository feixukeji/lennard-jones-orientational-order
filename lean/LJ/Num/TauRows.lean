import LJ.Num.TauSum

/-! The rows of the bounded pieces (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h hexNat Node X CardinalData positiveData)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-! ### The coefficients of the targets -/

noncomputable def dirB (t : ℝ) : ℝ := -(t * th 1 1 t)
noncomputable def dirA (t : ℝ) : ℝ := -th 1 1 t + t * th 2 1 t + dirB t
noncomputable def dualN (t : ℝ) : ℝ := 1 + 6 * th 0 0 t - t * (6 * th 1 0 t)
noncomputable def dualN' (t : ℝ) : ℝ := t * (6 * th 2 0 t) - 2 * (6 * th 1 0 t)
noncomputable def dualA (t : ℝ) : ℝ := dualN t + dualN' t

section tm

variable {z : ℝ} (hz : |z| ≤ 1) {tm tr : RB} {a c t : ℝ} (ha : tm.Mem a) (hc : tr.Mem c)
  (ht : t = a + c * z) (ht0 : 18 / 5 ≤ t)

include hz ha hc ht

lemma mem_expTab {σ i : ℕ} (hσ : σ ≤ 1) (hi : i < 6) :
    (aget (expTab tm tr σ) i).Mem z (Real.exp (-((tauNode i : ℝ) - σ) * t)) := by
  unfold expTab
  rw [aget_memo _ hi]
  have hge : 1 ≤ tauNode i := by unfold tauNode; split <;> norm_num
  have h1 := TM.mem_expAff hz (RB.mem_neg (RB.mem_mulInt ((tauNode i - σ : ℕ) : ℤ) ha))
    (RB.mem_neg (RB.mem_mulInt ((tauNode i - σ : ℕ) : ℤ) hc))
  have e : Real.exp (-((tauNode i : ℝ) - σ) * t) =
      Real.exp (-((((tauNode i - σ : ℕ) : ℤ) : ℝ) * a) + -((((tauNode i - σ : ℕ) : ℤ) : ℝ) * c) * z) := by
    congr 1
    rw [ht, Int.cast_natCast, Nat.cast_sub (by omega)]
    ring
  rw [e]; exact h1

include ht0

lemma mem_sumM {σ j : ℕ} (hσ : σ ≤ 1) (hj : j ≤ 2) :
    (sumM (expTab tm tr σ) j).Mem z (th j σ t) := by
  have hE := fun i (hi : i < 6) => mem_expTab hz ha hc ht hσ hi
  have h1 := TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add
    (TM.mem_mulInt (shellC 0 * (tauNode 0 : ℤ) ^ j) (hE 0 (by norm_num)))
    (TM.mem_mulInt (shellC 1 * (tauNode 1 : ℤ) ^ j) (hE 1 (by norm_num))))
    (TM.mem_mulInt (shellC 2 * (tauNode 2 : ℤ) ^ j) (hE 2 (by norm_num))))
    (TM.mem_mulInt (shellC 3 * (tauNode 3 : ℤ) ^ j) (hE 3 (by norm_num))))
    (TM.mem_mulInt (shellC 4 * (tauNode 4 : ℤ) ^ j) (hE 4 (by norm_num))))
    (TM.mem_mulInt (shellC 5 * (tauNode 5 : ℤ) ^ j) (hE 5 (by norm_num)))
  unfold sumM lin6
  refine TM.mem_widen tauTail h1 ?_
  have hn := th_near hj (σ := (σ : ℝ)) (by exact_mod_cast hσ) ht0
  have e : ((shellC 0 * (tauNode 0 : ℤ) ^ j : ℤ) : ℝ) * Real.exp (-((tauNode 0 : ℝ) - σ) * t) +
      ((shellC 1 * (tauNode 1 : ℤ) ^ j : ℤ) : ℝ) * Real.exp (-((tauNode 1 : ℝ) - σ) * t) +
      ((shellC 2 * (tauNode 2 : ℤ) ^ j : ℤ) : ℝ) * Real.exp (-((tauNode 2 : ℝ) - σ) * t) +
      ((shellC 3 * (tauNode 3 : ℤ) ^ j : ℤ) : ℝ) * Real.exp (-((tauNode 3 : ℝ) - σ) * t) +
      ((shellC 4 * (tauNode 4 : ℤ) ^ j : ℤ) : ℝ) * Real.exp (-((tauNode 4 : ℝ) - σ) * t) +
      ((shellC 5 * (tauNode 5 : ℤ) ^ j : ℤ) : ℝ) * Real.exp (-((tauNode 5 : ℝ) - σ) * t) =
      thF j σ t 1 + thF j σ t 3 + thF j σ t 4 + 2 * thF j σ t 7 + thF j σ t 9 +
      thF j σ t 12 := by
    unfold thF
    have s0 : shellC 0 = 1 := rfl
    have s1 : shellC 1 = 1 := rfl
    have s2 : shellC 2 = 1 := rfl
    have s3 : shellC 3 = 2 := rfl
    have s4 : shellC 4 = 1 := rfl
    have s5 : shellC 5 = 1 := rfl
    have n0 : tauNode 0 = 1 := rfl
    have n1 : tauNode 1 = 3 := rfl
    have n2 : tauNode 2 = 4 := rfl
    have n3 : tauNode 3 = 7 := rfl
    have n4 : tauNode 4 = 9 := rfl
    have n5 : tauNode 5 = 12 := rfl
    rw [s0, s1, s2, s3, s4, s5, n0, n1, n2, n3, n4, n5]
    push_cast
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  unfold tauTail
  norm_num

lemma mem_dirTgt : TgtAt (dirTgt tm tr) z t (dirA t) (dirB t) 0 := by
  have m0 := mem_sumM hz ha hc ht ht0 (σ := 1) (j := 1) le_rfl (by norm_num)
  have m1 := mem_sumM hz ha hc ht ht0 (σ := 1) (j := 2) le_rfl le_rfl
  rw [Nat.cast_one] at m0 m1
  have hT : (TM.aff tm tr).Mem z t := by rw [ht]; exact TM.mem_aff ha hc
  have hB := TM.mem_neg (TM.mem_mul hz hT m0)
  exact ⟨⟨a, c, ha, hc, ht⟩,
    TM.mem_add (TM.mem_add (TM.mem_neg m0) (TM.mem_mul hz hT m1)) hB, hB,
    TM.mem_const RB.mem_zero⟩

lemma mem_dualTgt : TgtAt (dualTgt tm tr) z t (dualA t) (dualN t) 0 := by
  have m0 := TM.mem_mulInt 6 (mem_sumM hz ha hc ht ht0 (σ := 0) (j := 0) zero_le_one (by norm_num))
  have m1 := TM.mem_mulInt 6 (mem_sumM hz ha hc ht ht0 (σ := 0) (j := 1) zero_le_one (by norm_num))
  have m2 := TM.mem_mulInt 6 (mem_sumM hz ha hc ht ht0 (σ := 0) (j := 2) zero_le_one le_rfl)
  rw [Nat.cast_zero] at m0 m1 m2
  have hT : (TM.aff tm tr).Mem z t := by rw [ht]; exact TM.mem_aff ha hc
  have hN := TM.mem_add (TM.mem_add (TM.mem_const (z := z) (RB.mem_ofInt 1)) m0)
    (TM.mem_neg (TM.mem_mul hz hT m1))
  have hA := TM.mem_add (TM.mem_add hN (TM.mem_mul hz hT m2)) (TM.mem_mulInt (-2) m1)
  have eA : ((1 : ℤ) : ℝ) + ((6 : ℤ) : ℝ) * th 0 0 t + -(t * (((6 : ℤ) : ℝ) * th 1 0 t)) +
      t * (((6 : ℤ) : ℝ) * th 2 0 t) + ((-2 : ℤ) : ℝ) * (((6 : ℤ) : ℝ) * th 1 0 t) = dualA t := by
    unfold dualA dualN dualN'
    push_cast; ring
  have eN : ((1 : ℤ) : ℝ) + ((6 : ℤ) : ℝ) * th 0 0 t + -(t * (((6 : ℤ) : ℝ) * th 1 0 t)) =
      dualN t := by
    unfold dualN
    push_cast; ring
  rw [eA] at hA
  rw [eN] at hN
  exact ⟨⟨a, c, ha, hc, ht⟩, hA, hN, TM.mem_const RB.mem_zero⟩

end tm

/-! ### Rows -/

/-- The data of the target at the six nodes. -/
noncomputable def nodeV (t A B C : ℝ) (i : ℕ) : ℝ := tgJ t A B C (i % 2) (tauNode (i / 2))

lemma mem_nodeVals {T : Tgt} {z t A B C : ℝ} (hz : |z| ≤ 1) (hT : TgtAt T z t A B C) {i : ℕ}
    (hi : i < 12) : (aget (nodeVals T) i).Mem z (nodeV t A B C i) := by
  unfold nodeVals
  dsimp only
  rw [aget_memo _ hi, aget_memo _ (by omega : i / 2 < 6)]
  have h1 := mem_tgtJet hz hT (cn := 8192 * tauNode (i / 2)) (rn := 8192) (K := 2)
    (Nat.mod_lt i (by norm_num))
  have ec : ((8192 * tauNode (i / 2) : ℕ) : ℝ) / 8192 = (tauNode (i / 2) : ℝ) := by
    rw [Nat.cast_mul]; push_cast; ring
  have er : ((8192 : ℕ) : ℝ) / 8192 = 1 := by norm_num
  rw [ec, er, one_pow, mul_one] at h1
  exact h1

/-- The coefficients of the solution on the first side. -/
noncomputable def coP (d v : ℕ → ℝ) : List (ℕ × ℝ) :=
  [(0, d 0), (1, d 1), (2, d 2), (15, d 3), (16, d 4), (17, d 5),
    (3, v 0), (4, v 1), (5, v 2), (6, v 3), (7, v 4), (8, v 5), (9, v 6), (10, v 7), (11, v 8),
    (12, v 9), (13, v 10), (14, v 11)]

/-- The coefficients on the second side. -/
noncomputable def coQ (d v : ℕ → ℝ) : List (ℕ × ℝ) :=
  [(15, d 0), (16, d 1), (17, d 2), (0, d 3), (1, d 4), (2, d 5),
    (18, v 0), (19, v 1), (20, v 2), (21, v 3), (22, v 4), (23, v 5), (24, v 6), (25, v 7),
    (26, v 8), (27, v 9), (28, v 10), (29, v 11)]

noncomputable def negL (l : List (ℕ × ℝ)) : List (ℕ × ℝ) := l.map fun p => (p.1, -p.2)

lemma combJ_negL (x : ℕ → X × X) (l : List (ℕ × ℝ)) (k : ℕ) (s : ℝ) :
    combJ x (negL l) k s = -combJ x l k s := by
  unfold combJ negL
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

section rows

variable {T : Tgt} {z t A B C : ℝ} (hT : TgtAt T z t A B C) {d v : Array TM} {d' v' : ℕ → ℝ}
  (hd : ∀ j < 6, (aget d j).Mem z (d' j)) (hv : ∀ i < 12, (aget v i).Mem z (v' i))
  {slack : RB} {sl : ℝ} (hs : slack.Mem sl) (org1 org2 : ℕ) (secT : Bool)

/-- The first row. -/
def row1 (T : Tgt) (d v : Array TM) (org1 : ℕ) (secT : Bool) (slack : RB) : Row :=
  ⟨true, T, [(0, -aget d 0), (1, -aget d 1), (2, -aget d 2),
      (15, -aget d 3), (16, -aget d 4), (17, -aget d 5),
      (3, -aget v 0), (4, -aget v 1), (5, -aget v 2), (6, -aget v 3), (7, -aget v 4),
      (8, -aget v 5), (9, -aget v 6), (10, -aget v 7), (11, -aget v 8), (12, -aget v 9),
      (13, -aget v 10), (14, -aget v 11)], org1, secT, slack⟩

/-- The second row. -/
def row2 (T : Tgt) (d v : Array TM) (org2 : ℕ) (slack : RB) : Row :=
  ⟨false, T, [(15, aget d 0), (16, aget d 1), (17, aget d 2),
      (0, aget d 3), (1, aget d 4), (2, aget d 5),
      (18, aget v 0), (19, aget v 1), (20, aget v 2), (21, aget v 3), (22, aget v 4),
      (23, aget v 5), (24, aget v 6), (25, aget v 7), (26, aget v 8), (27, aget v 9),
      (28, aget v 10), (29, aget v 11)], org2, true, slack⟩

lemma mkRows_eq (T : Tgt) (d v : Array TM) (org1 org2 : ℕ) (secT : Bool) (slack : RB) :
    mkRows T d v org1 org2 secT slack = [row1 T d v org1 secT slack, row2 T d v org2 slack] := rfl

include hT hd hv hs in
lemma row1_at : RowAt (row1 T d v org1 secT slack) z t A B C (negL (coP d' v')) sl := by
  refine ⟨fun _ => hT, ?_, hs⟩
  have D := fun j (hj : j < 6) => TM.mem_neg (hd j hj)
  have V := fun j (hj : j < 12) => TM.mem_neg (hv j hj)
  unfold CoAt negL coP row1
  simp only [List.map_cons, List.map_nil, List.forall₂_cons, List.forall₂_nil_left_iff, true_and,
    and_true]
  refine ⟨⟨by norm_num, D 0 (by norm_num)⟩, ⟨by norm_num, D 1 (by norm_num)⟩,
    ⟨by norm_num, D 2 (by norm_num)⟩, ⟨by norm_num, D 3 (by norm_num)⟩,
    ⟨by norm_num, D 4 (by norm_num)⟩, ⟨by norm_num, D 5 (by norm_num)⟩,
    ⟨by norm_num, V 0 (by norm_num)⟩, ⟨by norm_num, V 1 (by norm_num)⟩,
    ⟨by norm_num, V 2 (by norm_num)⟩, ⟨by norm_num, V 3 (by norm_num)⟩,
    ⟨by norm_num, V 4 (by norm_num)⟩, ⟨by norm_num, V 5 (by norm_num)⟩,
    ⟨by norm_num, V 6 (by norm_num)⟩, ⟨by norm_num, V 7 (by norm_num)⟩,
    ⟨by norm_num, V 8 (by norm_num)⟩, ⟨by norm_num, V 9 (by norm_num)⟩,
    ⟨by norm_num, V 10 (by norm_num)⟩, ⟨by norm_num, V 11 (by norm_num)⟩⟩

include hd hv hs in
lemma row2_at : RowAt (row2 T d v org2 slack) z t A B C (coQ d' v') sl := by
  refine ⟨fun h => absurd h (by simp [row2]), ?_, hs⟩
  unfold CoAt coQ row2
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, true_and, and_true]
  refine ⟨⟨by norm_num, hd 0 (by norm_num)⟩, ⟨by norm_num, hd 1 (by norm_num)⟩,
    ⟨by norm_num, hd 2 (by norm_num)⟩, ⟨by norm_num, hd 3 (by norm_num)⟩,
    ⟨by norm_num, hd 4 (by norm_num)⟩, ⟨by norm_num, hd 5 (by norm_num)⟩,
    ⟨by norm_num, hv 0 (by norm_num)⟩, ⟨by norm_num, hv 1 (by norm_num)⟩,
    ⟨by norm_num, hv 2 (by norm_num)⟩, ⟨by norm_num, hv 3 (by norm_num)⟩,
    ⟨by norm_num, hv 4 (by norm_num)⟩, ⟨by norm_num, hv 5 (by norm_num)⟩,
    ⟨by norm_num, hv 6 (by norm_num)⟩, ⟨by norm_num, hv 7 (by norm_num)⟩,
    ⟨by norm_num, hv 8 (by norm_num)⟩, ⟨by norm_num, hv 9 (by norm_num)⟩,
    ⟨by norm_num, hv 10 (by norm_num)⟩, ⟨by norm_num, hv 11 (by norm_num)⟩⟩

end rows

/-! ### The solution with given free data and node data -/

/-- The two lists of the solution. -/
noncomputable def solP (x : ℕ → X × X) (d v : ℕ → ℝ) (y : X × X) : CardinalData :=
  combD (fundP x) y.1 (coP d v)
noncomputable def solQ (x : ℕ → X × X) (d v : ℕ → ℝ) (y : X × X) : CardinalData :=
  combD (fundQ x) y.2 (coP d v)

lemma HJ_solP (x : ℕ → X × X) (d v : ℕ → ℝ) (y : X × X) (k : ℕ) (s : ℝ) :
    HJ (solP x d v y) (solQ x d v y) k s =
      combJ x (coP d v) k s + HJ (positiveData y.1) (positiveData y.2) k s :=
  (combJ_eq x y.1 y.2 (coP d v) k s).symm

lemma HJ_solQ (x : ℕ → X × X) (d v : ℕ → ℝ) (y : X × X) (k : ℕ) (s : ℝ) :
    HJ (solQ x d v y) (solP x d v y) k s =
      combJ x (coQ d v) k s + HJ (positiveData y.2) (positiveData y.1) k s := by
  unfold solP solQ
  rw [HJ_comb]
  congr 1

/-- The free data of the two lists. -/
lemma sol_extras (x : ℕ → X × X) (d v : ℕ → ℝ) (y : X × X) :
    ((solP x d v y).c₀ = d 0 ∧ (solP x d v y).d₀ = d 1 ∧ (solP x d v y).C = d 2) ∧
    ((solQ x d v y).c₀ = d 3 ∧ (solQ x d v y).d₀ = d 4 ∧ (solQ x d v y).C = d 5) := by
  unfold solP solQ combD combR coP fundP fundQ ind
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num

end LJCheck
