import LJ.Num.TauRow
import LJ.Num.TauInv
import LJCheck.TauRes

/-! The 15 fundamental solutions exist and are `10⁻⁹`-close to the reference lists. -/

open Complex
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData K S Scoords Q D Q_pos densityBound positiveData residues)
open LJ (sys trunc truncFun Pop jet extras)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

section nodes

variable {q : Quad} {r : Array (Coef × Coef)} (ok : TEnvOk q r)

include ok in
lemma mem_nodeG {p : ℕ} (hp : p < 2 * nPt q) :
    (aget (nodeG (mkCtx q)) p).Mem (I * π * fS q p) := by
  unfold nodeG
  rw [mkCtx_npt, aget_memo _ hp]
  have h := CB.mem_mulI (CB.mem_mulRB mem_piR (mem_freqH ok.ctx hp))
  have e : I * ((π : ℂ) * fS q p) = I * π * fS q p := by ring
  rwa [e] at h

include ok in
lemma mem_nodeCol {m k p : ℕ} (hm : m < 512) (hk : k < 2) (hp : p < 2 * nPt q) :
    (aget (aget (nodeCol (mkCtx q) (nodeG (mkCtx q)) (nodeTab (mkCtx q) (nodeG (mkCtx q))) m) k)
      p).Mem (phs (fS q p) k (m : ℝ) 1) := by
  have hg := mem_nodeG ok hp
  have ht : aget (nodeTab (mkCtx q) (nodeG (mkCtx q))) p =
      sqTab (cbexp (aget (nodeG (mkCtx q)) p)) 9 := by
    unfold nodeTab
    rw [mkCtx_npt, aget_memo _ hp]
  have h0 : (powBits (aget (nodeTab (mkCtx q) (nodeG (mkCtx q))) p) 9 0 m).Mem
      (Complex.exp (I * π * fS q p * (m : ℝ))) := by
    rw [ht]
    have h1 := mem_powBits (tab := sqTab (cbexp (aget (nodeG (mkCtx q)) p)) 9)
      (z := Complex.exp (I * π * fS q p)) (len := 10)
      (fun j hj => mem_sqTab (mem_cbexp hg) (by omega)) 9 0 m (by norm_num) (by omega)
    have e : Complex.exp (I * π * fS q p) ^ (2 ^ 0 * m) =
        Complex.exp (I * π * fS q p * (m : ℝ)) := by
      rw [pow_zero, one_mul, ← Complex.exp_nat_mul, mul_comm]
      push_cast; rfl
    rwa [e] at h1
  unfold nodeCol
  dsimp only
  rw [aget_memo _ hk, mkCtx_npt]
  interval_cases k
  · rw [if_pos rfl, aget_memo _ hp]
    unfold phs
    simpa using h0
  · rw [if_neg one_ne_zero, aget_memo _ hp, aget_memo _ hp]
    have h := CB.mem_mul h0 hg
    unfold phs
    have e : (I * π * fS q p * ((1 : ℝ) : ℂ)) ^ 1 / ((Nat.factorial 1 : ℕ) : ℂ) *
        Complex.exp (I * π * fS q p * ((m : ℝ) : ℂ)) =
        Complex.exp (I * π * fS q p * ((m : ℝ) : ℂ)) * (I * π * fS q p) := by
      simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one, Complex.ofReal_one, mul_one]
      ring
    rw [e]; exact h

include ok in
lemma mem_nodeJets {m f k : ℕ} (hm : m ≤ 276) (hf : f < 30) (hk : k < 2) :
    (aget (nodeJets (mkTEnv q r) (nodeG (mkCtx q)) (nodeTab (mkCtx q) (nodeG (mkCtx q))) m)
      (2 * f + k)).Mem (HJ (fundP (refX r) f) (fundQ (refX r) f) k (m : ℝ)) := by
  unfold nodeJets
  dsimp only
  rw [aget_memo _ (idx_lt hf hk), (idx_div hk).1, (idx_div hk).2, aget_memo _ hk, mkTEnv_X,
    mkCtx_npt]
  have h := mem_dotJet (k := k) ok hf (c := (m : ℝ)) (ρ := 1) (Nat.cast_nonneg m)
    (by exact_mod_cast hm) zero_le_one le_rfl (Or.inl (by omega))
    (fun p hp => mem_nodeCol ok (m := m) (by omega) hk hp)
  rwa [one_pow, mul_one] at h

/-- The targets of the 30 functions at the nodes. -/
noncomputable def tgtR (f j : ℕ) (s : ℝ) : ℝ :=
  if 3 ≤ f ∧ f < 15 ∧ (f - 3) % 2 = j ∧ s = (tauNode ((f - 3) / 2) : ℕ) then 1 else 0

lemma tgtR_nat (f j m : ℕ) : tgtR f j (m : ℝ) = if tgtInd f m j then 1 else 0 := by
  unfold tgtR tgtInd
  simp only [Nat.cast_inj, Bool.and_eq_true, decide_eq_true_iff, and_assoc, eq_comm (a := m)]

lemma mem_tgtInd (f j m : ℕ) :
    (if tgtInd f m j then RB.ofInt 1 else RB.zero).Mem (tgtR f j (m : ℝ)) := by
  rw [tgtR_nat]
  split
  · simpa using RB.mem_ofInt 1
  · exact RB.mem_zero

include ok in
lemma tauTerm_sound {f m : ℕ} (hf : f < 30) (hm0 : 0 < m) (hm : m % 12 ∈ residues) (hm276 : m ≤ 276)
    (hqr : ∀ k < 12, (qR k).pos = true) :
    (|(tgtR f 0 m - HJ (fundP (refX r) f) (fundQ (refX r) f) 0 (m : ℝ)) / Q m| +
      |((tgtR f 1 m - HJ (fundP (refX r) f) (fundQ (refX r) f) 1 (m : ℝ)) -
        D m * (tgtR f 0 m - HJ (fundP (refX r) f) (fundQ (refX r) f) 0 (m : ℝ))) / Q m|) *
        2 ^ 80 ≤
      (tauTerm (nodeJets (mkTEnv q r) (nodeG (mkCtx q)) (nodeTab (mkCtx q) (nodeG (mkCtx q))) m)
        f m : ℝ) := by
  have h0 := RB.mem_sub (mem_nodeJets ok hm276 hf (k := 0) (by norm_num)) (mem_tgtInd f 0 m)
  have h1 := RB.mem_sub (mem_nodeJets ok hm276 hf (k := 1) (by norm_num)) (mem_tgtInd f 1 m)
  rw [add_zero] at h0
  set v0 := HJ (fundP (refX r) f) (fundQ (refX r) f) 0 (m : ℝ) with hv0
  set v1 := HJ (fundP (refX r) f) (fundQ (refX r) f) 1 (m : ℝ) with hv1
  have h12 : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hiq := RB.mem_inv (mem_qR m hm) (hqr _ h12)
  have hD := mem_dR m hm
  have a0 := RB.abs_le_absHi (RB.mem_mul h0 hiq)
  have a1 := RB.abs_le_absHi (RB.mem_mul (RB.mem_sub h1 (RB.mem_mul hD h0)) hiq)
  unfold tauTerm
  dsimp only
  have e0 : |(tgtR f 0 m - v0) / Q m| = |(v0 - tgtR f 0 m) * (Q m)⁻¹| := by
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_sub_comm]
  have e1 : |((tgtR f 1 m - v1) - D m * (tgtR f 0 m - v0)) / Q m| =
      |((v1 - tgtR f 1 m) - D m * (v0 - tgtR f 0 m)) * (Q m)⁻¹| := by
    rw [div_eq_mul_inv, abs_mul, abs_mul, ← abs_neg]
    congr 2; ring
  rw [e0, e1, add_mul, Int.cast_add]
  exact add_le_add a0 a1

end nodes

/-! ### Existence -/

lemma tauNode_le (i : ℕ) : tauNode i ≤ 12 := by
  unfold tauNode; split <;> norm_num

lemma tgtR_far (f j : ℕ) {m : ℕ} (hm : 12 < m) : tgtR f j (m : ℝ) = 0 := by
  unfold tgtR
  rw [if_neg]
  rintro ⟨-, -, -, h⟩
  have h2 : m = tauNode ((f - 3) / 2) := by exact_mod_cast h
  have := tauNode_le ((f - 3) / 2)
  omega

lemma abs_tgtR_le (f j : ℕ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    |tgtR f j (n : ℝ)| ≤ Real.exp (c * 12) * Real.exp (-c * (n : ℝ)) := by
  rcases le_or_gt n 12 with h | h
  · have h1 : |tgtR f j (n : ℝ)| ≤ 1 := by
      unfold tgtR; split <;> simp
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (n : ℝ) ≤ 12 := by exact_mod_cast h
    nlinarith
  · rw [tgtR_far f j h, abs_zero]; positivity

/-- `x b` is the exact solution with number `b`. -/
def IsFund (x : ℕ → X × X) : Prop := ∀ f < 30, ∀ ni : Node × Bool,
  (fundP x f).x ni - S (fundQ x f).x ni =
    jet (fun s => tgtR f 0 s - K (extras (fundQ x f)) 0 s)
      (fun s => tgtR f 1 s - K (extras (fundQ x f)) 1 s) ni

lemma exists_sol {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am) {u0 u1 v0 v1 : ℝ → ℝ}
    (hu : Memℓp (jet u0 u1) 1) (hv : Memℓp (jet v0 v1) 1) :
    ∃ x : X × X, (∀ ni, x.1 ni - S x.2 ni = jet u0 u1 ni) ∧
      (∀ ni, x.2 ni - S x.1 ni = jet v0 v1 ni) := by
  obtain ⟨x, hx⟩ := (sys_bijective_of_blockOk hA).2 (⟨jet u0 u1, hu⟩, ⟨jet v0 v1, hv⟩)
  refine ⟨x, fun ni => ?_, fun ni => ?_⟩
  · exact congrArg (fun z : X × X => z.1 ni) hx
  · exact congrArg (fun z : X × X => z.2 ni) hx

lemma memℓp_tgt (f : ℕ) (p : CardinalData) :
    Memℓp (jet (fun s => tgtR f 0 s - K p 0 s) (fun s => tgtR f 1 s - K p 1 s)) 1 := by
  obtain ⟨M0, h0, b0⟩ := LJ.bound_K p 0
  obtain ⟨M1, h1, b1⟩ := LJ.bound_K p 1
  have hk := OAI.SharpPlanar.kappa_pos
  set E := Real.exp (OAI.SharpPlanar.kappa * 12) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine LJ.memℓp_jet (A := E + (M0 + M1)) hk (by positivity) (fun n => ?_) (fun n => ?_)
  · have he := (Real.exp_pos (-OAI.SharpPlanar.kappa * (n.val : ℝ))).le
    have h2 := abs_tgtR_le f 0 n.val hk.le
    have h3 := b0 n.val (Nat.cast_nonneg _)
    have h4 := mul_nonneg h1 he
    have h5 := abs_sub (tgtR f 0 n.val) (K p 0 n.val)
    linarith
  · have he := (Real.exp_pos (-OAI.SharpPlanar.kappa * (n.val : ℝ))).le
    have h2 := abs_tgtR_le f 1 n.val hk.le
    have h3 := b1 n.val (Nat.cast_nonneg _)
    have h4 := mul_nonneg h0 he
    have h5 := abs_sub (tgtR f 1 n.val) (K p 1 n.val)
    linarith

theorem exists_fund {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am) : ∃ x, IsFund x := by
  have h : ∀ b : ℕ, ∃ x : X × X,
      (∀ ni, x.1 ni - S x.2 ni = jet (fun s => tgtR b 0 s - K ⟨0, 0, 0, 0⟩ 0 s)
        (fun s => tgtR b 1 s - K ⟨0, 0, 0, 0⟩ 1 s) ni) ∧
      (∀ ni, x.2 ni - S x.1 ni =
        jet (fun s => tgtR (b + 15) 0 s - K ⟨ind b 2, ind b 0, ind b 1, 0⟩ 0 s)
          (fun s => tgtR (b + 15) 1 s - K ⟨ind b 2, ind b 0, ind b 1, 0⟩ 1 s) ni) :=
    fun b => exists_sol hA (memℓp_tgt _ _) (memℓp_tgt _ _)
  choose x h1 h2 using h
  refine ⟨x, fun f hf ni => ?_⟩
  by_cases h15 : f < 15
  · have e1 : fundP x f = ⟨ind f 2, ind f 0, ind f 1, (x f).1⟩ := by unfold fundP; rw [if_pos h15]
    have e2 : fundQ x f = ⟨0, 0, 0, (x f).2⟩ := by unfold fundQ; rw [if_pos h15]
    rw [e1, e2]
    exact h1 f ni
  · obtain ⟨b, rfl⟩ : ∃ b, f = b + 15 := ⟨f - 15, by omega⟩
    have e1 : fundP x (b + 15) = ⟨0, 0, 0, (x b).2⟩ := by
      unfold fundP; rw [if_neg h15, Nat.add_sub_cancel]
    have e2 : fundQ x (b + 15) = ⟨ind b 2, ind b 0, ind b 1, (x b).1⟩ := by
      unfold fundQ; rw [if_neg h15, Nat.add_sub_cancel]
    rw [e1, e2]
    exact h2 b ni

/-- Values and slopes of the fundamental functions at the nodes. -/
lemma IsFund.node {x : ℕ → X × X} (hx : IsFund x) {f k : ℕ} (hf : f < 30) (hk : k < 2) (n : Node) :
    HJ (fundP x f) (fundQ x f) k n.val = tgtR f k n.val := by
  have h := LJ.interpolation_of_eq (fundP x f) (fundQ x f) (tgtR f 0) (tgtR f 1) (hx f hf) n
  interval_cases k
  · rw [HJ_zero]; exact h.1
  · rw [HJ_one]; exact h.2

/-! ### Closeness -/

/-- The residual of a reference pair. -/
lemma resid_eq (p q p' q' : CardinalData) (t t' : ℝ → ℝ) (hq : extras q' = extras q)
    (h : ∀ ni : Node × Bool, p'.x ni - S q'.x ni =
      jet (fun s => t s - K (extras q') 0 s) (fun s => t' s - K (extras q') 1 s) ni)
    (ni : Node × Bool) :
    ((p'.x - p.x) - S (q'.x - q.x)) ni =
      jet (fun s => t s - K q 0 s) (fun s => t' s - K q 1 s) ni - p.x ni := by
  have e : ((p'.x - p.x) - S (q'.x - q.x)) ni = (p'.x ni - S q'.x ni) - p.x ni + S q.x ni := by
    rw [map_sub]
    change (p'.x ni - p.x ni) - (S q'.x ni - S q.x ni) = _
    ring
  rw [e, h, hq, OAI.SharpPlanar.S_apply]
  have k0 : ∀ ell s, K q ell s = K (positiveData q.x) ell s + K (extras q) ell s :=
    fun ell s => LJ.Q_D_split _ ell s
  unfold LJ.jet OAI.SharpPlanar.Scoords
  simp only [k0]
  have hq := (Q_pos ni.1.val).ne'
  split <;> field_simp <;> ring

lemma xref_far (co : Coef) {ni : Node × Bool} (hn : 276 < ni.1.val) : xref co ni = 0 := by
  have h2 : xref co - trunc 276 (xref co) = 0 := by
    unfold xref
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : nodeNat k ≤ 276 := (nodeNat_le_iff k).mpr (Finset.mem_range.mp hk)
    have hv : (node k).val = nodeNat k := rfl
    rw [map_add, trunc_single, trunc_single]
    simp only [hv, if_pos hk', sub_self]
  have h3 := congrArg (fun z : X => z ni) h2
  have h4 : (xref co - trunc 276 (xref co)) ni = xref co ni - truncFun 276 (xref co) ni := rfl
  have h5 : (0 : X) ni = 0 := rfl
  simp only [h4, h5] at h3
  unfold LJ.truncFun at h3
  rw [if_neg (by omega), sub_zero] at h3
  exact h3

lemma n1_Rx_eq (g : X) : n1 (Rx g) =
    ∑ i ∈ Finset.range 138, (|g (node i, false)| + |g (node i, true)|) := by
  have e1 : n1 (Rx g) = ∑ k ∈ Finset.range 276, |g (coord k)| :=
    Fin.sum_univ_eq_sum_range (fun k => |g (coord k)|) 276
  have e2 : ∀ n, ∑ k ∈ Finset.range (2 * n), |g (coord k)| =
      ∑ i ∈ Finset.range n, (|g (node i, false)| + |g (node i, true)|) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        ih]
      have a : coord (2 * n) = (node n, false) := by
        have h1 : (2 * n) / 2 = n := by omega
        have h2 : (2 * n) % 2 = 0 := by omega
        unfold coord; rw [h1, h2]; rfl
      have c : coord (2 * n + 1) = (node n, true) := by
        have h1 : (2 * n + 1) / 2 = n := by omega
        have h2 : (2 * n + 1) % 2 = 1 := by omega
        unfold coord; rw [h1, h2]; rfl
      rw [a, c]; ring
  rw [e1]
  exact e2 138

section close

variable {q : Quad} {r : Array (Coef × Coef)} (ok : TEnvOk q r) {x : ℕ → X × X} (hx : IsFund x)

/-- The residual of the reference function `f`. -/
noncomputable def resG (r : Array (Coef × Coef)) (x : ℕ → X × X) (f : ℕ) : X :=
  ((fundP x f).x - (fundP (refX r) f).x) - S ((fundQ x f).x - (fundQ (refX r) f).x)

include hx in
lemma resG_apply {f : ℕ} (hf : f < 30) (ni : Node × Bool) : resG r x f ni =
    jet (fun s => tgtR f 0 s - K (fundQ (refX r) f) 0 s)
      (fun s => tgtR f 1 s - K (fundQ (refX r) f) 1 s) ni - (fundP (refX r) f).x ni := by
  refine resid_eq _ _ _ _ _ _ ?_ (hx f hf) ni
  have h := (fund_sub_data x r f).2
  unfold LJ.extras
  rw [h.1, h.2.1, h.2.2]

include ok hx in
lemma resG_finite {f : ℕ} (hf : f < 30) (hqr : ∀ k < 12, (qR k).pos = true)
    (h : tauResOk (mkTEnv q r) = true) : ‖trunc 276 (resG r x f)‖ ≤ 8 / 10 ^ 12 := by
  unfold tauResOk at h
  dsimp only at h
  have h1 := allUpto_spec h f hf
  rw [decide_eq_true_iff, mkTEnv_X, sumInt_eq] at h1
  set T : ℕ → ℤ := fun i => tauTerm (nodeJets (mkTEnv q r) (nodeG (mkCtx q))
    (nodeTab (mkCtx q) (nodeG (mkCtx q))) (nodeNat i)) f (nodeNat i) with hT
  have h2 : (∑ i ∈ Finset.range 138, T i) ≤ unit / 125000000000 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h1
    rw [hT]
    dsimp only
    rw [aget_memo _ (Finset.mem_range.mp hi)]
  have hsum : n1 (Rx (resG r x f)) * 2 ^ 80 ≤ ((∑ i ∈ Finset.range 138, T i : ℤ) : ℝ) := by
    rw [n1_Rx_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hn := nodeNat_isNode i
    have hs := tauTerm_sound ok hf hn.1 hn.2 ((nodeNat_le_iff i).mpr (Finset.mem_range.mp hi)) hqr
    have hr := residual_entry (fundP (refX r) f) (fundQ (refX r) f) (tgtR f 0) (tgtR f 1) rfl
      (resG r x f) (resG_apply hx hf) (node i)
    have hv : ((node i).val : ℝ) = (nodeNat i : ℝ) := rfl
    have hv' : Q (node i).val = Q (nodeNat i) := rfl
    have hv'' : D (node i).val = D (nodeNat i) := rfl
    rw [hv, hv', hv'', ← HJ_zero, ← HJ_one] at hr
    rw [hr.1, hr.2]
    exact hs
  rw [norm_trunc_eq]
  have h3 : ((∑ i ∈ Finset.range 138, T i : ℤ) : ℝ) ≤ 2 ^ 80 / 125000000000 := by
    have h2' : ((∑ i ∈ Finset.range 138, T i : ℤ) : ℝ) ≤ ((unit / 125000000000 : ℤ) : ℝ) := by
      exact_mod_cast h2
    have h4 := ediv_bounds unit 125000000000 (by norm_num)
    rw [unit_cast] at h4
    have e3 : (((125000000000 : ℤ)) : ℝ) = 125000000000 := by norm_num
    rw [e3] at h4
    linarith [h4.1]
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  refine le_of_mul_le_mul_right ((hsum.trans h3).trans_eq ?_) p
  ring

include ok hx in
lemma resG_tail {f : ℕ} (hf : f < 30) :
    ‖resG r x f - trunc 276 (resG r x f)‖ ≤ 179 / 100 * 5965 * 37 * (6 * (2 ^ 75 : ℝ)⁻¹) := by
  have hf' : (f + 15) % 30 < 30 := Nat.mod_lt _ (by norm_num)
  have hn := (normOk_of_check (p := fundQ (refX r) f) (lstQ_eq r hf ▸ ok.nrm _ hf')
    (extrasQ (refX r) f)).2
  have hW : 25 * |(fundQ (refX r) f).C| + densityBound * (|(fundQ (refX r) f).c₀| +
      |(fundQ (refX r) f).d₀| + ‖(fundQ (refX r) f).x‖) ≤ 5965 := by
    have h1 : ‖(fundQ (refX r) f).x‖ ≤ 20 := by
      rw [(repQ r f).x]; exact (norm_xref_le _).trans hn
    have h2 := mul_le_mul densityBound_le
      (show |(fundQ (refX r) f).c₀| + |(fundQ (refX r) f).d₀| + ‖(fundQ (refX r) f).x‖ ≤ 30 by
        linarith [extrasQ (refX r) f]) (by positivity) (by norm_num)
    have h3 : |(fundQ (refX r) f).C| ≤ 1 := by
      unfold fundQ ind
      split <;> dsimp only <;> [skip; split] <;> norm_num
    linarith
  refine jet_tail_le (W := 5965) (u0 := fun s => tgtR f 0 s - K (fundQ (refX r) f) 0 s)
    (u1 := fun s => tgtR f 1 s - K (fundQ (refX r) f) 1 s) (by norm_num) (fun ni hni => ?_)
    (fun n hn => ?_)
  · rw [resG_apply hx hf, (repP r f).x, xref_far _ hni, sub_zero]
  · rw [tgtR_far f 0 (by omega), tgtR_far f 1 (by omega), zero_sub, zero_sub, abs_neg, abs_neg]
    exact K_node_le hW n.val

include ok hx in
theorem closeT_of_check {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am)
    (hqr : ∀ k < 12, (qR k).pos = true) (h : tauResOk (mkTEnv q r) = true) : CloseT r x := by
  intro b hb
  set e : X × X := x b - refX r b with he
  have hb30 : b < 30 := by omega
  have hb30' : b + 15 < 30 := by omega
  have h15 : ¬ b + 15 < 15 := by omega
  have g1 : (sys e).1 = resG r x b := by
    unfold resG fundP fundQ
    rw [if_pos hb, if_pos hb, if_pos hb, if_pos hb]
    rfl
  have g2 : (sys e).2 = resG r x (b + 15) := by
    unfold resG fundP fundQ
    rw [if_neg h15, if_neg h15, if_neg h15, if_neg h15, Nat.add_sub_cancel]
    rfl
  have hP : ‖Pop 276 (sys e)‖ ≤ 8 / 10 ^ 12 := by
    rw [LJ.Pop_apply, g1, g2]
    exact max_le (resG_finite ok hx hb30 hqr h) (resG_finite ok hx hb30' hqr h)
  have hQ : ‖sys e - Pop 276 (sys e)‖ ≤ 179 / 100 * 5965 * 37 * (6 * (2 ^ 75 : ℝ)⁻¹) := by
    have e2 : sys e - Pop 276 (sys e) =
        ((sys e).1 - trunc 276 (sys e).1, (sys e).2 - trunc 276 (sys e).2) := rfl
    rw [e2, g1, g2]
    exact max_le (resG_tail ok hx hb30) (resG_tail ok hx hb30')
  have hinv := sys_inv_bound hA e
  have hsmall : ‖e‖ ≤ 1 / 10 ^ 9 := by
    have p75 : (2 ^ 75 : ℝ)⁻¹ = 1 / 37778931862957161709568 := by norm_num
    rw [p75] at hQ
    linarith
  exact ⟨(norm_fst_le e).trans hsmall, (norm_snd_le e).trans hsmall⟩

end close

/-- The outcome of the residual check. -/
theorem tauRes_sound {qs rs : String} (hq : checkQuad qs = true) (h : tauRes qs rs = true)
    {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am) :
    TEnvOk (parseQuad qs) (parseRefT rs) ∧
      ∃ x : ℕ → X × X, IsFund x ∧ CloseT (parseRefT rs) x := by
  unfold tauRes at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hr⟩, hqr⟩, hres⟩ := h
  have ok := tenvOk_of_check qs (parseRefT rs) hq hc hr
  obtain ⟨x, hx⟩ := exists_fund hA
  exact ⟨ok, x, hx, closeT_of_check ok hx hA (allUpto_spec hqr) hres⟩

/-- The part of a solution coming from data at the far nodes. -/
lemma far_norm {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am) {y : X × X} {u0 u1 : ℝ → ℝ}
    (h1 : ∀ ni : Node × Bool, y.1 ni - S y.2 ni = jet u0 u1 ni)
    (h2 : ∀ ni : Node × Bool, y.2 ni - S y.1 ni = 0) {a b : ℝ}
    (ha : ∑' n : Node, (if n.val ≤ 276 then |u0 n.val| + |u1 n.val| else 0) ≤ a)
    (hsa : Summable fun n : Node => if n.val ≤ 276 then |u0 n.val| + |u1 n.val| else 0)
    (hb : ∑' n : Node, (if n.val ≤ 276 then 0 else |u0 n.val| + |u1 n.val|) ≤ b)
    (hsb : Summable fun n : Node => if n.val ≤ 276 then 0 else |u0 n.val| + |u1 n.val|) :
    ‖y‖ ≤ 71001 / 1000 * (179 / 100 * a) + 5600000 * (179 / 100 * b) := by
  have hs1 : ∀ ni, (sys y).1 ni = jet u0 u1 ni := h1
  have hs2 : (sys y).2 = 0 := lp.ext (funext h2)
  have hP : ‖Pop 276 (sys y)‖ ≤ 179 / 100 * a := by
    rw [LJ.Pop_apply, hs2, map_zero]
    have ha0 : 0 ≤ a := (tsum_nonneg fun n => by split <;> positivity).trans ha
    refine max_le ?_ (by rw [norm_zero]; positivity)
    rw [OAI.SharpPlanar.X_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by norm_num))
    rw [← tsum_mul_left]
    refine (OAI.SharpPlanar.X_summable_pairs _).tsum_le_tsum (fun n => ?_) (hsa.mul_left _)
    change |truncFun 276 (sys y).1 (n, false)| + |truncFun 276 (sys y).1 (n, true)| ≤ _
    unfold LJ.truncFun
    dsimp only
    split
    · rw [hs1, hs1]; exact jet_pair u0 u1 n
    · simp
  have hQ : ‖sys y - Pop 276 (sys y)‖ ≤ 179 / 100 * b := by
    have e2 : sys y - Pop 276 (sys y) =
        ((sys y).1 - trunc 276 (sys y).1, (sys y).2 - trunc 276 (sys y).2) := rfl
    rw [e2, hs2, map_zero, sub_zero]
    have hb0 : 0 ≤ b := (tsum_nonneg fun n => by split <;> positivity).trans hb
    refine max_le ?_ (by rw [norm_zero]; positivity)
    rw [OAI.SharpPlanar.X_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num))
    rw [← tsum_mul_left]
    refine (OAI.SharpPlanar.X_summable_pairs _).tsum_le_tsum (fun n => ?_) (hsb.mul_left _)
    change |(sys y).1 (n, false) - truncFun 276 (sys y).1 (n, false)| +
      |(sys y).1 (n, true) - truncFun 276 (sys y).1 (n, true)| ≤ _
    unfold LJ.truncFun
    dsimp only
    split
    · simp
    · rw [sub_zero, sub_zero, hs1, hs1]; exact jet_pair u0 u1 n
  exact (sys_inv_bound hA y).trans (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num))
    (mul_le_mul_of_nonneg_left hQ (by norm_num)))

end LJCheck
