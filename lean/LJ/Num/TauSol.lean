import LJ.Num.TauFar

/-! The solution belonging to a convex combination of two pairs of rows, and its signs. -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h Node X CardinalData positiveData residues)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-! ### Combinations of coefficient lists -/

lemma combJ_coP_conv (x : ℕ → X × X) (d v d' v' : ℕ → ℝ) (l m : ℝ) (k : ℕ) (s : ℝ) :
    l * combJ x (coP d v) k s + m * combJ x (coP d' v') k s =
      combJ x (coP (fun i => l * d i + m * d' i) (fun i => l * v i + m * v' i)) k s := by
  unfold combJ coP
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma combJ_coQ_conv (x : ℕ → X × X) (d v d' v' : ℕ → ℝ) (l m : ℝ) (k : ℕ) (s : ℝ) :
    l * combJ x (coQ d v) k s + m * combJ x (coQ d' v') k s =
      combJ x (coQ (fun i => l * d i + m * d' i) (fun i => l * v i + m * v' i)) k s := by
  unfold combJ coQ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- No contribution at the far nodes. -/
lemma combJ_coP_far {x : ℕ → X × X} (hx : IsFund x) (d v : ℕ → ℝ) {k : ℕ} (hk : k < 2) (n : Node)
    (hn : 12 < n.val) : combJ x (coP d v) k n.val = 0 := by
  rw [combJ_node hx (by simp [coP]) hk n]
  unfold combR coP
  simp [tgtR_far _ k hn]

/-! ### Rows with parameters -/

/-- The parameters of a pair of rows. -/
structure PairInst where
  T : Tgt
  d : Array TM
  v : Array TM
  slack : RB
  t : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  sl : ℝ
  d' : ℕ → ℝ
  v' : ℕ → ℝ

namespace PairInst

/-- The first row. -/
noncomputable def fst (P : PairInst) (org1 : ℕ) (secT : Bool) : RowInst :=
  ⟨row1 P.T P.d P.v org1 secT P.slack, P.t, P.A, P.B, P.C, P.sl, negL (coP P.d' P.v')⟩

/-- The second row. -/
noncomputable def snd (P : PairInst) (org2 : ℕ) : RowInst :=
  ⟨row2 P.T P.d P.v org2 P.slack, P.t, P.A, P.B, P.C, P.sl, coQ P.d' P.v'⟩

structure Ok (P : PairInst) (z : ℝ) (org1 org2 : ℕ) (secT : Bool) : Prop where
  mem1 : row1 P.T P.d P.v org1 secT P.slack ∈ allRows
  mem2 : row2 P.T P.d P.v org2 P.slack ∈ allRows
  tgt : TgtAt P.T z P.t P.A P.B P.C
  d : ∀ j < 6, (aget P.d j).Mem z (P.d' j)
  v : ∀ i < 12, (aget P.v i).Mem z (P.v' i)
  slack : P.slack.Mem P.sl

variable {P : PairInst} {z : ℝ} {org1 org2 : ℕ} {secT : Bool}

lemma Ok.fst (h : P.Ok z org1 org2 secT) : (P.fst org1 secT).Ok z :=
  ⟨h.mem1, row1_at h.tgt h.d h.v h.slack org1 secT⟩

lemma Ok.snd (h : P.Ok z org1 org2 secT) : (P.snd org2).Ok z :=
  ⟨h.mem2, row2_at h.d h.v h.slack org2⟩

lemma fst_G (P : PairInst) (x : ℕ → X × X) (y : X × X) (k : ℕ) (s : ℝ) :
    (P.fst org1 secT).G x (-y.1) (-y.2) k s =
      -(combJ x (coP P.d' P.v') k s + HJ (positiveData y.1) (positiveData y.2) k s) := by
  unfold RowInst.G PairInst.fst
  rw [combJ_negL, HJ_pos_neg]; ring

lemma snd_G (P : PairInst) (x : ℕ → X × X) (y : X × X) (k : ℕ) (s : ℝ) :
    (P.snd org2).G x y.2 y.1 k s =
      combJ x (coQ P.d' P.v') k s + HJ (positiveData y.2) (positiveData y.1) k s := rfl

lemma fst_T (P : PairInst) (k : ℕ) (s : ℝ) :
    (P.fst org1 secT).T k s = tgJ P.t P.A P.B P.C k s := by
  unfold RowInst.T PairInst.fst row1; simp

lemma snd_T (P : PairInst) (k : ℕ) (s : ℝ) : (P.snd org2).T k s = 0 := by
  unfold RowInst.T PairInst.snd row2; simp

end PairInst

/-! ### The solution -/

/-- A solution of the first order interpolation problem with data `U` for the first list and `0`
for the second one, with the prescribed free data, and its signs. -/
structure Sol (U : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (org1 org2 : ℕ) (p q : CardinalData) : Prop where
  extra : (p.c₀ = d 0 ∧ p.d₀ = d 1 ∧ p.C = d 2) ∧ (q.c₀ = d 3 ∧ q.d₀ = d 4 ∧ q.C = d 5)
  node1 : ∀ n : Node, ∀ k < 2, HJ p q k n.val = U k n.val
  node2 : ∀ n : Node, ∀ k < 2, HJ q p k n.val = 0
  pos1 : (org1 ≠ 0 → U 0 0 = HJ p q 0 0) → ∀ s : ℝ, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) →
    HJ p q 0 s < U 0 s
  pos2 : (org2 ≠ 0 → HJ q p 0 0 = 0) → ∀ s : ℝ, 0 < s → (∀ n : Node, s ≠ (n.val : ℝ)) →
    0 < HJ q p 0 s
  zero1 : org1 = 0 → HJ p q 0 0 < U 0 0
  zero2 : org2 = 0 → 0 < HJ q p 0 0
  quad1 : ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, |s - 1| ≤ ρ → c * (s - 1) ^ 2 ≤ U 0 s - HJ p q 0 s

/-- Everything provided by the certificates. -/
structure TauEnv (qs rs : String) (Ap Am : Fv →ₗ[ℝ] Fv) (x : ℕ → X × X) : Prop where
  ok : TEnvOk (parseQuad qs) (parseRefT rs)
  hP : checkPCore (mkCtx (parseQuad qs)) = true
  hc : TauChecks qs rs
  hA : BlockOk Ap Am
  fund : IsFund x
  close : CloseT (parseRefT rs) x

theorem sol_of_rows {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X}
    (env : TauEnv qs rs Ap Am x) {z : ℝ} (hz : |z| ≤ 1) {P Q : PairInst} {org1 org2 : ℕ} {secT : Bool}
    (hP : P.Ok z org1 org2 secT) (hQ : Q.Ok z org1 org2 secT) (ho1 : org1 ≤ 2) (ho2 : org2 ≤ 1)
    {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (h1 : l + m = 1) {U : ℕ → ℝ → ℝ}
    (hU : TrueTgt org1 secT (fun k s => l * tgJ P.t P.A P.B P.C k s + m * tgJ Q.t Q.A Q.B Q.C k s)
      (l * P.sl + m * Q.sl) U)
    (hfar : ∀ s : ℝ, 179 / 2 ≤ s → |2 * U 2 s| ≤ 1 / 1000) (hb : FarBound U)
    (hv : ∀ i < 12, l * P.v' i + m * Q.v' i = U (i % 2) (tauNode (i / 2))) :
    ∃ p q : CardinalData, Sol U (fun i => l * P.d' i + m * Q.d' i) org1 org2 p q := by
  obtain ⟨y, hy1, hy2, hy⟩ := exists_far env.hA hb
  set d : ℕ → ℝ := fun i => l * P.d' i + m * Q.d' i with hd
  set v : ℕ → ℝ := fun i => l * P.v' i + m * Q.v' i with hvd
  have hy1' : ‖-y.1‖ ≤ 4 / 10 ^ 8 := by rwa [norm_neg]
  have hy2' : ‖-y.2‖ ≤ 4 / 10 ^ 8 := by rwa [norm_neg]
  have fP := hP.fst
  have fQ := hQ.fst
  have sP := hP.snd
  have sQ := hQ.snd
  have F1 := facts_conv env.ok env.hc hz env.close hy1' hy2' fP fQ (x := x) ho1 rfl rfl hl hm h1
  have F2 := facts_conv env.ok env.hc hz env.close hy2 hy1 sP sQ (x := x)
    (ho2.trans (by norm_num)) rfl rfl hl hm h1
  have g1 : (fun k s => l * (P.fst org1 secT).G x (-y.1) (-y.2) k s +
      m * (Q.fst org1 secT).G x (-y.1) (-y.2) k s) =
      fun k s => -HJ (solP x d v y) (solQ x d v y) k s := by
    funext k s
    rw [P.fst_G, Q.fst_G, HJ_solP, hd, hvd, ← combJ_coP_conv]
    linear_combination -(HJ (positiveData y.1) (positiveData y.2) k s) * h1
  have g2 : (fun k s => l * (P.snd org2).G x y.2 y.1 k s + m * (Q.snd org2).G x y.2 y.1 k s) =
      fun k s => HJ (solQ x d v y) (solP x d v y) k s := by
    funext k s
    rw [P.snd_G, Q.snd_G, HJ_solQ, hd, hvd, ← combJ_coQ_conv]
    linear_combination (HJ (positiveData y.2) (positiveData y.1) k s) * h1
  have t1 : (fun k s => l * (P.fst org1 secT).T k s + m * (Q.fst org1 secT).T k s) =
      fun k s => l * tgJ P.t P.A P.B P.C k s + m * tgJ Q.t Q.A Q.B Q.C k s := by
    funext k s; rw [P.fst_T, Q.fst_T]
  have t2 : (fun k s => l * (P.snd org2).T k s + m * (Q.snd org2).T k s) =
      fun (_ : ℕ) (_ : ℝ) => (0 : ℝ) := by
    funext k s; rw [P.snd_T, Q.snd_T]; ring
  rw [g1, t1] at F1
  rw [g2, t2] at F2
  have n1 : ∀ n : Node, ∀ k < 2, HJ (solP x d v y) (solQ x d v y) k n.val = U k n.val := by
    intro n k hk
    rw [HJ_solP, (hy n k hk).1, combJ_coP env.fund d v (V := fun k n => U k n) hv hk n]
    split <;> simp
  have n2 : ∀ n : Node, ∀ k < 2, HJ (solQ x d v y) (solP x d v y) k n.val = 0 := by
    intro n k hk
    rw [HJ_solQ, (hy n k hk).2, combJ_coQ env.fund d v hk n, add_zero]
  refine ⟨solP x d v y, solQ x d v y, sol_extras x d v y, n1, n2, fun h00 s hs hne => ?_,
    fun h00 s hs hne => ?_, fun h0 => ?_, fun h0 => ?_, ?_⟩
  · have key := F1.pos ho1 hU (fun n k hk => by rw [n1 n k hk]; ring)
      (fun h => by rw [h00 h]; ring) (fun s hs hne => ?_) hs hne
    · linarith
    · -- the tail
      have hn : ∀ (R : PairInst), ∀ n : Node, 13 ≤ n.val → ∀ k < 2,
          U k n.val + (R.fst org1 secT).G x (-y.1) (-y.2) k n.val = 0 := by
        intro R n hn k hk
        rw [R.fst_G, combJ_coP_far env.fund _ _ hk n (by omega), (hy n k hk).1,
          if_neg (by omega)]
        ring
      have a := tail_single env.ok hz env.close hy1' hy2' env.hc env.hP fP hU.jet hfar (hn P) hs hne
      have b := tail_single env.ok hz env.close hy1' hy2' env.hc env.hP fQ hU.jet hfar (hn Q) hs hne
      have c := conv_lt hl hm h1 a b
      have e := congrFun (congrFun g1 0) s
      linear_combination c + e + (U 0 s) * h1
  · have key := F2.pos (U := fun _ _ => 0) (ho2.trans (by norm_num))
      (trueTgt_self (fun k x => by simpa using hasDerivAt_const x (0 : ℝ))
        (by change org2 ≠ 2; omega))
      (fun n k hk => by rw [n2 n k hk]; ring)
      (fun h => by rw [h00 h]; ring) (fun s hs hne => ?_) hs hne
    · linarith
    · have hn : ∀ (R : PairInst), ∀ n : Node, 13 ≤ n.val → ∀ k < 2,
          (fun (_ : ℕ) (_ : ℝ) => (0 : ℝ)) k n.val + (R.snd org2).G x y.2 y.1 k n.val = 0 := by
        intro R n _ k hk
        rw [R.snd_G, combJ_coQ env.fund _ _ hk n, (hy n k hk).2]
        simp
      have h0 : IsJetA (fun (_ : ℕ) (_ : ℝ) => (0 : ℝ)) :=
        fun k x => by simpa using hasDerivAt_const x (0 : ℝ)
      have a := tail_single env.ok hz env.close hy2 hy1 env.hc env.hP sP h0 (by simp) (hn P) hs hne
      have b := tail_single env.ok hz env.close hy2 hy1 env.hc env.hP sQ h0 (by simp) (hn Q) hs hne
      have c := conv_lt hl hm h1 a b
      have e := congrFun (congrFun g2 0) s
      linarith
  · have key := F1.pos_zero h0 hU
    linarith
  · have key := F2.pos_zero (U := fun _ _ => 0) h0
      (trueTgt_self (fun k x => by simpa using hasDerivAt_const x (0 : ℝ))
        (by change org2 ≠ 2; omega))
    linarith
  · have a0 := n1 ⟨1, by decide⟩ 0 (by norm_num)
    have a1 := n1 ⟨1, by decide⟩ 1 (by norm_num)
    simp only [Nat.cast_one] at a0 a1
    obtain ⟨c, ρ, hc, hρ, h⟩ := F1.quad hU (by rw [a0]; ring) (by rw [a1]; ring)
    exact ⟨c, ρ, hc, hρ, fun s hs => (h s hs).trans (le_of_eq (by ring))⟩

end LJCheck
