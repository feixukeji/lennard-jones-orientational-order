import LJ.Num.Spectral
import LJ.Num.HBounds
import LJ.FiniteBlock

/-! Soundness of the finite block: the entries of `S`, the approximate inverses and the
invertibility of the interpolation operator. -/

open Complex Metric
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (b b_pos h h_pos B B_pos Node X u v complexU complexV density CardinalData
  K kernelMoment complexLambda complexZ lambda z diskCenter densityBound positiveData S Scoords
  Q D Q_pos)

attribute [local irreducible] mkA6 kappaR zetaR

set_option linter.unusedSectionVars false
variable [LJ.Pot] [PotB] [PotOk]

/-! ### Coordinates -/

/-- The `k`-th coordinate of the finite block. -/
def coord (k : ℕ) : Node × Bool := (node (k / 2), decide (k % 2 = 1))

lemma coord_inj : Function.Injective coord := by
  intro a b hab
  simp only [coord, Prod.mk.injEq] at hab
  have h1 : a / 2 = b / 2 := nodeNat_inj (congrArg Subtype.val hab.1)
  have h2 : (a % 2 = 1) ↔ (b % 2 = 1) := decide_eq_decide.mp hab.2
  omega

/-- `K (positive e_k)` at a node. -/
noncomputable def Kc (k ell m : ℕ) : ℝ :=
  K (positiveData (lp.single (E := fun _ : Node × Bool => ℝ) 1 (coord k) 1)) ell m

noncomputable def basisC (k j : ℕ) (t : ℂ) : ℂ :=
  if k % 2 = 1 then complexV (nodeNat (k / 2)) j t else complexU (nodeNat (k / 2)) j t

noncomputable def gInt (k ell m j : ℕ) (t : ℂ) : ℂ :=
  basisC k j t * (complexLambda t * (I * π * complexZ t) ^ ell *
    Complex.exp (I * π * complexZ t * m))

lemma Kc_eq (k ell m : ℕ) :
    Kc k ell m = (∑ j ∈ Finset.range 6,
      ∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, gInt k ell m j t).re := by
  unfold Kc K
  have h0 : (positiveData (lp.single (E := fun _ : Node × Bool => ℝ) 1 (coord k) 1)).C = 0 := rfl
  rw [h0]
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [density_single]
  unfold gInt basisC kernelMoment coord
  simp only [OAI.SharpPlanar.complexU_real, OAI.SharpPlanar.complexV_real,
    OAI.SharpPlanar.complexLambda_real, OAI.SharpPlanar.complexZ_real, Complex.ofReal_one,
    one_mul, decide_eq_true_eq]
  simp only [node]
  push_cast
  ring

lemma differentiableAt_gInt (k ell m : ℕ) {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : t ∈ closedBall (diskCenter j : ℂ) (1 / 6)) :
    DifferentiableAt ℂ (gInt k ell m j) t := by
  have ht' : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6 := by
    rwa [mem_closedBall, dist_eq_norm] at ht
  have hne : t + I * (h : ℂ) ≠ 0 := OAI.SharpPlanar.disk_denominator_ne hj ht'
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast b_pos.ne'
  have hZ : DifferentiableAt ℂ complexZ t := by
    unfold complexZ
    fun_prop (disch := exact hne)
  have hL : DifferentiableAt ℂ complexLambda t := by
    unfold complexLambda
    fun_prop (disch := exact mul_ne_zero hb hne)
  have hB : DifferentiableAt ℂ (basisC k j) t := by
    unfold basisC
    split
    · unfold complexV; fun_prop
    · unfold complexU; fun_prop
  unfold gInt
  refine hB.mul ((hL.mul ?_).mul ?_)
  · exact ((differentiableAt_const _).mul hZ).pow ell
  · exact (((differentiableAt_const _).mul hZ).mul_const _).cexp

lemma norm_gInt_le (k ell m : ℕ) (hell : ell ≤ 1) {j : ℕ} (hj : j < 6) {t : ℂ}
    (ht : t ∈ closedBall (diskCenter j : ℂ) (1 / 6)) :
    ‖gInt k ell m j t‖ ≤
      2 ^ (16 + (756 * nodeNat (k / 2) + 999) / 1000 + (368 * m + 999) / 1000) := by
  have ht' : ‖t - (diskCenter j : ℂ)‖ ≤ 1 / 6 := by
    rwa [mem_closedBall, dist_eq_norm] at ht
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have hZ := (OAI.SharpPlanar.disk_z_bound hj ht').le
  have hZi := (OAI.SharpPlanar.disk_z_imaginary_simple hj ht').le
  have hL := (OAI.SharpPlanar.disk_lambda_bound hj ht').le
  set e1 := (756 * nodeNat (k / 2) + 999) / 1000 with he1
  set e2 := (368 * m + 999) / 1000 with he2
  have hbasis : ‖basisC k j t‖ ≤ 420 * 2 ^ e1 := by
    have h := norm_complexUV_le (nodeNat (k / 2)) j hj ht'
    unfold basisC
    split
    · exact h.2
    · exact h.1
  have hpow : ‖(I * π * complexZ t) ^ ell‖ ≤ 20 := by
    have h1 : ‖I * π * complexZ t‖ ≤ 20 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hπ]
      have := mul_le_mul_of_nonneg_left hZ hπ.le
      nlinarith
    rw [norm_pow]
    interval_cases ell
    · norm_num
    · simpa using h1
  have hexp : ‖Complex.exp (I * π * complexZ t * m)‖ ≤ 2 ^ e2 := by
    rw [Complex.norm_exp]
    refine exp_le_two_pow e2 ?_
    have e : (I * π * complexZ t * m).re = π * (-(complexZ t).im) * m := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : -(complexZ t).im ≤ 81 / 1000 := by linarith
    have h2 : π * -(complexZ t).im * m ≤ π * (81 / 1000) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hπ.le) hm
    have h3 : 368 * m ≤ 1000 * e2 := by rw [he2]; omega
    have h4 : (368 : ℝ) * m ≤ 1000 * (e2 : ℝ) := by exact_mod_cast h3
    have h6 := Real.pi_lt_d6
    nlinarith
  unfold gInt
  rw [norm_mul, norm_mul, norm_mul]
  have h5 : ‖complexLambda t‖ * ‖(I * π * complexZ t) ^ ell‖ ≤ 5 * 20 :=
    mul_le_mul hL hpow (norm_nonneg _) (by norm_num)
  have h6 := mul_le_mul h5 hexp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 * 20)
  have h7 := mul_le_mul hbasis h6 (by positivity) (by positivity)
  refine h7.trans ?_
  rw [pow_add, pow_add]
  have p1 : (0 : ℝ) < 2 ^ e1 := by positivity
  have p2 : (0 : ℝ) < 2 ^ e2 := by positivity
  generalize (2 : ℝ) ^ e1 = A at p1 ⊢
  generalize (2 : ℝ) ^ e2 = C at p2 ⊢
  have p3 := mul_pos p1 p2
  nlinarith

/-! ### The table of `K (e_k)` -/

section table

variable {q : Quad} (ok : CtxOk q)

include ok in
lemma mem_kvEntry {i p : ℕ} (hp : p < 6 * q.nq) (hi : i < 276) :
    (kvEntry (mkCtx q) i p).Mem ((wv q p : ℂ) * (lambda (tv q p) *
      (I * π * z (tv q p)) ^ (i % 2) * Complex.exp (I * π * z (tv q p) * nodeNat (i / 2)))) := by
  have hp' : p < nPt q := by unfold nPt; omega
  have hm : nodeNat (i / 2) ≤ 276 := (nodeNat_le_iff _).mpr (by omega)
  have hpow := mem_powBits (tab := aget (mkCtx q).zTab p) (len := 23)
    (z := Complex.exp (I * π * z (tv q p) / 8192))
    (fun j hj => mem_zTab ok hp' (by omega)) 22 0 (8192 * nodeNat (i / 2)) (by norm_num) (by omega)
  have e : Complex.exp (I * π * z (tv q p) / 8192) ^ (2 ^ 0 * (8192 * nodeNat (i / 2))) =
      Complex.exp (I * π * z (tv q p) * nodeNat (i / 2)) := by
    rw [pow_zero, one_mul, exp_base_pow]
    congr 1; push_cast; ring
  rw [e] at hpow
  have hv := CB.mem_mulRB (mem_w hp) (CB.mem_mul (mem_lam ok hp') hpow)
  unfold kvEntry
  dsimp only
  split
  · rename_i h0
    rw [h0, pow_zero, mul_one]
    exact hv
  · have h1 : i % 2 = 1 := by omega
    have hz := CB.mem_mulI (CB.mem_mulRB mem_piR (mem_z ok hp'))
    have h2 := CB.mem_mul hv hz
    rw [h1, pow_one]
    have e2 : (wv q p : ℂ) * (lambda (tv q p) * (I * π * z (tv q p)) *
        Complex.exp (I * π * z (tv q p) * nodeNat (i / 2))) =
        (wv q p : ℂ) * (lambda (tv q p) *
          Complex.exp (I * π * z (tv q p) * nodeNat (i / 2))) * (I * ((π : ℂ) * z (tv q p))) := by
      ring
    rw [e2]; exact h2

include ok in
lemma mem_gvEntry {k p : ℕ} (hp : p < 6 * q.nq) (hk : k < 276) :
    (gvEntry (mkCtx q) k p).Mem (basisC k (p / q.nq) (tv q p)) := by
  have hk' : k / 2 + 1 < 139 := by omega
  have hn : n0Nat (k / 2 + 1) = nodeNat (k / 2) := by simp [n0Nat]
  unfold gvEntry basisC
  dsimp only
  split
  · rename_i h0
    rw [if_neg (by omega : ¬ k % 2 = 1)]
    have h := mem_ph_u ok hp hk'
    rw [hn] at h
    rwa [OAI.SharpPlanar.complexU_real]
  · have h1 : k % 2 = 1 := by omega
    rw [if_pos h1]
    have h := mem_ph_v ok hp hk'
    rw [hn] at h
    rwa [OAI.SharpPlanar.complexV_real]

end table

/-- Enclosure of the real part of a long complex dot product. -/
lemma dot_bound (N : ℕ) (a c : ℕ → CB) (α β : ℕ → ℂ) (ha : ∀ p < N, (a p).Mem (α p))
    (hc : ∀ p < N, (c p).Mem (β p)) (Ea Ec : ℕ) (hEa : ∀ p < N, (a p).rad ≤ Ea)
    (hEc : ∀ p < N, (c p).rad ≤ Ec) :
    |(∑ p ∈ Finset.range N, α p * β p).re * 2 ^ 80 -
        (shr (∑ p ∈ Finset.range N, ((a p).re * (c p).re - (a p).im * (c p).im)) : ℝ)| ≤
      ((((∑ p ∈ Finset.range N, (a p).nrm) * Ec + (∑ p ∈ Finset.range N, (c p).nrm) * Ea +
        N * Ea * Ec) >>> (80 : ℕ) + 2 : ℕ) : ℝ) := by
  set S0 : ℤ := ∑ p ∈ Finset.range N, ((a p).re * (c p).re - (a p).im * (c p).im) with hS0
  set T : ℕ := (∑ p ∈ Finset.range N, (a p).nrm) * Ec + (∑ p ∈ Finset.range N, (c p).nrm) * Ea +
    N * Ea * Ec with hT
  have hterm : ∀ p ∈ Finset.range N,
      |(α p * β p).re * 2 ^ 80 -
        ((((a p).re * (c p).re - (a p).im * (c p).im : ℤ)) : ℝ) / 2 ^ 80| ≤
      (((a p).nrm : ℝ) * Ec + ((c p).nrm : ℝ) * Ea + (Ea : ℝ) * Ec) / 2 ^ 80 := by
    intro p hp
    have hp' := Finset.mem_range.mp hp
    set ca : ℂ := ((a p).re : ℂ) + (a p).im * I with hca
    set cc : ℂ := ((c p).re : ℂ) + (c p).im * I with hcc
    set da := α p * 2 ^ 80 - ca with hda
    set dc := β p * 2 ^ 80 - cc with hdc
    have h1 : ‖da‖ ≤ (Ea : ℝ) := (ha p hp').trans (by exact_mod_cast hEa p hp')
    have h2 : ‖dc‖ ≤ (Ec : ℝ) := (hc p hp').trans (by exact_mod_cast hEc p hp')
    have e : α p * β p * 2 ^ 80 = (ca * cc + (ca * dc + cc * da + da * dc)) / 2 ^ 80 := by
      have hα : α p = (ca + da) / 2 ^ 80 := by rw [hda]; field_simp; ring
      have hβ : β p = (cc + dc) / 2 ^ 80 := by rw [hdc]; field_simp; ring
      rw [hα, hβ]; field_simp; ring
    have hre : (α p * β p).re * 2 ^ 80 = (α p * β p * 2 ^ 80).re := by
      have e80 : (2 : ℂ) ^ 80 = ((2 ^ 80 : ℝ) : ℂ) := by push_cast; rfl
      rw [e80, Complex.re_mul_ofReal]
    have hcr : (ca * cc).re = ((((a p).re * (c p).re - (a p).im * (c p).im : ℤ)) : ℝ) := by
      rw [hca, hcc]
      simp [Complex.mul_re]
    have e80 : (2 : ℂ) ^ 80 = ((2 ^ 80 : ℝ) : ℂ) := by push_cast; rfl
    rw [hre, e, e80, Complex.div_ofReal_re, Complex.add_re, hcr, ← sub_div, add_sub_cancel_left,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul (CB.norm_mid_le (a p)) h2 (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (CB.norm_mid_le (c p)) h1 (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
  have hsum : |(∑ p ∈ Finset.range N, α p * β p).re * 2 ^ 80 - (S0 : ℝ) / 2 ^ 80| ≤
      (T : ℝ) / 2 ^ 80 := by
    have e : (∑ p ∈ Finset.range N, α p * β p).re * 2 ^ 80 - (S0 : ℝ) / 2 ^ 80 =
        ∑ p ∈ Finset.range N, ((α p * β p).re * 2 ^ 80 -
          ((((a p).re * (c p).re - (a p).im * (c p).im : ℤ)) : ℝ) / 2 ^ 80) := by
      rw [Complex.re_sum, Finset.sum_mul, hS0, Int.cast_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hT]
    push_cast
    ring
  have h1 := abs_shr_sub S0
  have h2 := natShift_bound T
  have key : |(∑ p ∈ Finset.range N, α p * β p).re * 2 ^ 80 - (shr S0 : ℝ)| ≤
      (T : ℝ) / 2 ^ 80 + 1 := by
    refine (abs_sub_le _ ((S0 : ℝ) / 2 ^ 80) _).trans (add_le_add hsum h1)
  refine key.trans ?_
  push_cast
  linarith

section table

variable {q : Quad} (ok : CtxOk q)

include ok in
lemma mem_kTable {i k : ℕ} (hi : i < 276) (hk : k < 276) :
    (aget (kTable (mkCtx q)) (dimF * i + k)).Mem (Kc k (i % 2) (nodeNat (i / 2))) := by
  have hd : dimF = 276 := rfl
  have hn := ok.quad.nq
  have hlt : dimF * i + k < dimF * dimF := by rw [hd]; omega
  have hdiv : (dimF * i + k) / dimF = i := by rw [hd]; omega
  have hmod : (dimF * i + k) % dimF = k := by rw [hd]; omega
  unfold kTable
  dsimp only
  rw [aget_memo _ hlt, hdiv, hmod, mkCtx_nq]
  set N := 6 * q.nq with hN
  have hid : i < dimF := by rw [hd]; exact hi
  have hkd : k < dimF := by rw [hd]; exact hk
  rw [aget_memo _ hid, aget_memo _ hkd, aget_memo _ hid, aget_memo _ hkd, aget_memo _ hid,
    aget_memo _ hkd]
  set kv := memo N (kvEntry (mkCtx q) i) with hkv
  set gv := memo N (gvEntry (mkCtx q) k) with hgv
  set α : ℕ → ℂ := fun p => (wv q p : ℂ) * (lambda (tv q p) *
    (I * π * z (tv q p)) ^ (i % 2) * Complex.exp (I * π * z (tv q p) * nodeNat (i / 2))) with hα
  set β : ℕ → ℂ := fun p => basisC k (p / q.nq) (tv q p) with hβ
  have hkm : ∀ p < N, (aget kv p).Mem (α p) := by
    intro p hp
    rw [hkv, aget_memo _ hp]
    exact mem_kvEntry ok (hN ▸ hp) hi
  have hgm : ∀ p < N, (aget gv p).Mem (β p) := by
    intro p hp
    rw [hgv, aget_memo _ hp]
    exact mem_gvEntry ok (hN ▸ hp) hk
  have hdot := dot_bound N (aget kv) (aget gv) α β hkm hgm (rowStat kv N).2 (rowStat gv N).2
    (fun p hp => le_maxNat (fun p => (aget kv p).rad) hp)
    (fun p hp => le_maxNat (fun p => (aget gv p).rad) hp)
  have e1 : (∑ p ∈ Finset.range N, (aget kv p).nrm) = (rowStat kv N).1 := by
    rw [rowStat, sumNat_eq]
  have e2 : (∑ p ∈ Finset.range N, (aget gv p).nrm) = (rowStat gv N).1 := by
    rw [rowStat, sumNat_eq]
  have e3 : (∑ p ∈ Finset.range N, ((aget kv p).re * (aget gv p).re -
      (aget kv p).im * (aget gv p).im)) = dotRe kv gv N := by
    rw [dotRe, sumInt_eq]
  rw [e1, e2, e3] at hdot
  -- quadrature error
  set m := nodeNat (i / 2) with hm
  have hell : i % 2 ≤ 1 := by omega
  set E : ℕ := 16 + (756 * nodeNat (k / 2) + 999) / 1000 + (368 * m + 999) / 1000 with hE
  have hquad : |Kc k (i % 2) m - (∑ p ∈ Finset.range N, α p * β p).re| * 2 ^ 80 ≤
      (qErr m (nodeNat (k / 2)) : ℝ) := by
    have herr : ∀ j ∈ Finset.range 6,
        ‖(∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, gInt k (i % 2) m j t) -
          ∑ p ∈ Finset.range 180, α (180 * j + p) * β (180 * j + p)‖ ≤
          2 ^ E * (2 ^ 360)⁻¹ := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨e1', e2'⟩ := interval_sub hj'
      have h := quad_piece ok.quad (f := gInt k (i % 2) m j) (c := diskCenter j) (M := 2 ^ E)
        (fun t ht => differentiableAt_gInt k (i % 2) m hj' ht)
        (fun t ht => norm_gInt_le k (i % 2) m hell hj' ht)
      rw [e1', e2'] at h
      have e : (∑ p ∈ Finset.range 180, ((qw q p / 12 : ℝ) : ℂ) *
            gInt k (i % 2) m j ((diskCenter j + qx q p / 12 : ℝ) : ℂ)) =
          ∑ p ∈ Finset.range 180, α (180 * j + p) * β (180 * j + p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hw, ht, hdv, _⟩ := quad_point ok hj' (Finset.mem_range.mp hp)
        simp only [hα, hβ, gInt, hdv]
        rw [← ht, hw]
        simp only [OAI.SharpPlanar.complexLambda_real, OAI.SharpPlanar.complexZ_real]
        ring
      rwa [e] at h
    have hsplit : (∑ p ∈ Finset.range N, α p * β p) =
        ∑ j ∈ Finset.range 6, ∑ p ∈ Finset.range 180, α (180 * j + p) * β (180 * j + p) := by
      have : N = 6 * 180 := by rw [hN, hn]
      rw [this]
      exact sum_range_split6 _
    have hsub : Kc k (i % 2) m - (∑ p ∈ Finset.range N, α p * β p).re =
        (∑ j ∈ Finset.range 6, ((∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, gInt k (i % 2) m j t) -
          ∑ p ∈ Finset.range 180, α (180 * j + p) * β (180 * j + p))).re := by
      rw [Kc_eq, hsplit, ← Complex.sub_re, Finset.sum_sub_distrib]
    rw [hsub]
    have htot : ‖∑ j ∈ Finset.range 6,
        ((∫ t in (j : ℝ) / 6..((j : ℝ) + 1) / 6, gInt k (i % 2) m j t) -
          ∑ p ∈ Finset.range 180, α (180 * j + p) * β (180 * j + p))‖ ≤
        6 * (2 ^ E * (2 ^ 360)⁻¹) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum herr).trans (le_of_eq ?_))
      simp
    refine le_trans (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans htot)
      (by positivity)) ?_
    have e6 : (6 : ℝ) * (2 ^ E * (2 ^ 360)⁻¹) * 2 ^ 80 = 6 * 2 ^ E / 2 ^ 280 := by
      have h360 : (2 : ℝ) ^ 360 = 2 ^ 280 * 2 ^ 80 := by rw [← pow_add]
      rw [h360]; field_simp
    rw [e6]
    unfold qErr
    set e : ℕ := 17 + (756 * nodeNat (k / 2) + 999) / 1000 + (368 * m + 999) / 1000 with he
    have hEe : E + 1 = e := by rw [hE, he]; omega
    have h2E : (2 : ℝ) ^ e = 2 * 2 ^ E := by rw [← hEe, pow_succ]; ring
    dsimp only
    split
    · rename_i hsmall
      have h1 : (2 : ℝ) ^ E ≤ 2 ^ 276 := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Nat.cast_one, div_le_one (by positivity)]
      calc (6 : ℝ) * 2 ^ E ≤ 2 ^ 3 * 2 ^ 276 :=
            mul_le_mul (by norm_num) h1 (by positivity) (by positivity)
        _ = 2 ^ 279 := by rw [← pow_add]
        _ ≤ 2 ^ 280 := pow_le_pow_right₀ (by norm_num) (by omega)
    · rename_i hbig
      rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity), ← pow_add]
      have e7 : e + 3 - 280 + 280 = E + 4 := by omega
      rw [e7, pow_add (2 : ℝ) E 4, mul_comm ((2 : ℝ) ^ E)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold RB.Mem
  dsimp only
  have hrad : ((((rowStat kv N).1 * (rowStat gv N).2 + (rowStat gv N).1 * (rowStat kv N).2 +
        N * (rowStat kv N).2 * (rowStat gv N).2) >>> (80 : ℕ) + 2 +
        qErr m (nodeNat (k / 2)) : ℕ) : ℝ) =
      ((((rowStat kv N).1 * (rowStat gv N).2 + (rowStat gv N).1 * (rowStat kv N).2 +
        N * (rowStat kv N).2 * (rowStat gv N).2) >>> (80 : ℕ) + 2 : ℕ) : ℝ) +
        (qErr m (nodeNat (k / 2)) : ℝ) := by
    rw [Nat.cast_add]
  rw [hrad]
  have e9 : Kc k (i % 2) m * 2 ^ 80 - (shr (dotRe kv gv N) : ℝ) =
      (Kc k (i % 2) m - (∑ p ∈ Finset.range N, α p * β p).re) * 2 ^ 80 +
      ((∑ p ∈ Finset.range N, α p * β p).re * 2 ^ 80 - (shr (dotRe kv gv N) : ℝ)) := by ring
  rw [e9]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80), add_comm (((_ : ℕ) : ℝ))]
  exact add_le_add hquad hdot

end table

/-! ### `Q` and `D` -/

lemma residue_cases (m : ℕ) (hm : m % 12 ∈ OAI.SharpPlanar.residues) :
    m % 12 = 0 ∨ m % 12 = 1 ∨ m % 12 = 3 ∨ m % 12 = 4 ∨ m % 12 = 7 ∨ m % 12 = 9 := by
  simpa [OAI.SharpPlanar.residues] using hm

lemma mem_qR (m : ℕ) (hm : m % 12 ∈ OAI.SharpPlanar.residues) : (qR (m % 12)).Mem (Q m) := by
  rw [← OAI.SharpPlanar.Q_mod]
  have p2 := RB.mem_mul mem_piR mem_piR
  have dv3 : ∀ {a : RB} {x : ℝ}, a.Mem x → (a.divNat 3).Mem (x / 3) := by
    intro a x h; simpa using RB.mem_divNat (k := 3) (by norm_num) h
  have two : ∀ {a : RB} {x : ℝ}, a.Mem x → (RB.mulInt 2 a).Mem (2 * x) := by
    intro a x h; simpa using RB.mem_mulInt 2 h
  have o2 : (RB.ofInt 2).Mem 2 := by simpa using RB.mem_ofInt 2
  have small := RB.mem_mul (dv3 (two p2)) (RB.mem_sub o2 (two mem_bR))
  have big := RB.mem_mul (dv3 (two p2)) (RB.mem_add o2 (two mem_bR))
  have third := dv3 p2
  have hlt : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have ec : ∀ x : ℝ, 2 * (π * π) / 3 * x = (2 * π ^ 2 / 3) * x := fun x => by ring
  rcases residue_cases m hm with h | h | h | h | h | h <;> rw [h]
  · have e : Q 0 = π * π / 3 := by rw [OAI.SharpPlanar.Q_0, sq]
    rw [e]; unfold qR; exact third
  · have e : Q 1 = 2 * (π * π) / 3 * (2 - 2 * b) := by rw [OAI.SharpPlanar.Q_1, sq]
    rw [e]; unfold qR; exact small
  · have e : Q 3 = 2 * (π * π) / 3 * (2 - 2 * b) := by rw [OAI.SharpPlanar.Q_3, sq]
    rw [e]; unfold qR; exact small
  · have e : Q 4 = π * π / 3 := by rw [OAI.SharpPlanar.Q_4, sq]
    rw [e]; unfold qR; exact third
  · have e : Q 7 = 2 * (π * π) / 3 * (2 + 2 * b) := by rw [OAI.SharpPlanar.Q_7, sq]
    rw [e]; unfold qR; exact big
  · have e : Q 9 = 2 * (π * π) / 3 * (2 + 2 * b) := by rw [OAI.SharpPlanar.Q_9, sq]
    rw [e]; unfold qR; exact big

lemma mem_dR (m : ℕ) (hm : m % 12 ∈ OAI.SharpPlanar.residues) : (dR (m % 12)).Mem (D m) := by
  rw [← OAI.SharpPlanar.D_mod]
  have dv : ∀ {a : RB} {x : ℝ} (n : ℕ), 0 < n → a.Mem x → (a.divNat n).Mem (x / n) :=
    fun n hn h => RB.mem_divNat hn h
  have mi : ∀ {a : RB} {x : ℝ} (k : ℤ), a.Mem x → (RB.mulInt k a).Mem (k * x) :=
    fun k h => RB.mem_mulInt k h
  have o3 : (RB.ofInt 3).Mem 3 := by simpa using RB.mem_ofInt 3
  have two := mi 2 mem_bR
  have d0 := dv 9 (by norm_num) (RB.mem_mul (mi (-7) mem_piR) mem_bR)
  have d4 := dv 9 (by norm_num) (RB.mem_mul (mi 7 mem_piR) mem_bR)
  have d1 := dv 18 (by norm_num) (RB.mem_mul mem_piR (RB.mem_add o3 two))
  have d9 := dv 18 (by norm_num) (RB.mem_mul mem_piR (RB.mem_sub o3 two))
  push_cast at d0 d4 d1 d9
  rcases residue_cases m hm with h | h | h | h | h | h <;> rw [h]
  · have e : D 0 = -7 * π * b / 9 := OAI.SharpPlanar.D_0
    rw [e]; unfold dR; exact d0
  · have e : D 1 = π * (3 + 2 * b) / 18 := OAI.SharpPlanar.D_1
    rw [e]; unfold dR; exact d1
  · have e : D 3 = -(π * (3 + 2 * b) / 18) := by rw [OAI.SharpPlanar.D_3]; ring
    rw [e]; unfold dR; exact RB.mem_neg d1
  · have e : D 4 = 7 * π * b / 9 := OAI.SharpPlanar.D_4
    rw [e]; unfold dR; exact d4
  · have e : D 7 = -(π * (3 - 2 * b) / 18) := by rw [OAI.SharpPlanar.D_7]; ring
    rw [e]; unfold dR; exact RB.mem_neg d9
  · have e : D 9 = π * (3 - 2 * b) / 18 := OAI.SharpPlanar.D_9
    rw [e]; unfold dR; exact d9

/-! ### The finite block -/

/-- `⟨e_i, S e_k⟩`. -/
noncomputable def Dm (i k : ℕ) : ℝ :=
  S (lp.single (E := fun _ : Node × Bool => ℝ) 1 (coord k) 1) (coord i)

lemma Dm_eq (i k : ℕ) : Dm i k =
    if i % 2 = 1 then
      (D (nodeNat (i / 2)) * Kc k 0 (nodeNat (i / 2)) - Kc k 1 (nodeNat (i / 2))) /
        Q (nodeNat (i / 2))
    else -Kc k 0 (nodeNat (i / 2)) / Q (nodeNat (i / 2)) := by
  unfold Dm
  rw [OAI.SharpPlanar.S_apply]
  unfold Scoords coord Kc coord
  dsimp only [node]
  simp only [decide_eq_true_eq]

section table

variable {q : Quad} (ok : CtxOk q) (hq : ∀ r < 12, (qR r).pos = true)

include ok hq in
lemma mem_dMat {i k : ℕ} (hi : i < 276) (hk : k < 276) :
    (aget (dMat (mkCtx q)) (dimF * i + k)).Mem (Dm i k) := by
  have hd : dimF = 276 := rfl
  have hlt : dimF * i + k < dimF * dimF := by rw [hd]; omega
  have hdiv : (dimF * i + k) / dimF = i := by rw [hd]; omega
  have hmod : (dimF * i + k) % dimF = k := by rw [hd]; omega
  set m := nodeNat (i / 2) with hm
  have hres : m % 12 ∈ OAI.SharpPlanar.residues := (nodeNat_isNode _).2
  have h12 : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hQm := mem_qR m hres
  have hDm := mem_dR m hres
  have hiq := RB.mem_inv hQm (hq _ h12)
  unfold dMat
  dsimp only
  rw [aget_memo _ hlt, hdiv, hmod, ← hm, aget_memo _ h12, aget_memo _ h12, Dm_eq, ← hm]
  split
  · rename_i h0
    rw [if_neg (by omega : ¬ i % 2 = 1)]
    have h := mem_kTable ok hi hk
    rw [h0, ← hm] at h
    have e : -Kc k 0 m / Q m = -(Kc k 0 m * (Q m)⁻¹) := by rw [div_eq_mul_inv, neg_mul]
    rw [e]
    exact RB.mem_neg (RB.mem_mul h hiq)
  · have h1 : i % 2 = 1 := by omega
    rw [if_pos h1]
    have hi1 : i - 1 < 276 := by omega
    have ha := mem_kTable ok hi1 hk
    have hb := mem_kTable ok hi hk
    have e1 : (i - 1) % 2 = 0 := by omega
    have e2 : (i - 1) / 2 = i / 2 := by omega
    rw [e1, e2, ← hm] at ha
    rw [h1, ← hm] at hb
    rw [div_eq_mul_inv]
    exact RB.mem_mul (RB.mem_sub (RB.mem_mul hDm ha) hb) hiq

end table

/-! ### The approximate inverse -/

noncomputable def Rm (R : Array ℤ) (i k : ℕ) : ℝ := (R.getD (dimF * i + k) 0 : ℝ) / 2 ^ 30

/-- What `checkInv` establishes. -/
structure InvOk (R : Array ℤ) (eps : ℝ) : Prop where
  normR : ∀ k < 276, ∑ i ∈ Finset.range 276, |Rm R i k| ≤ 33
  resid : ∀ j < 276, ∑ i ∈ Finset.range 276,
    |(if i = j then (1 : ℝ) else 0) -
      ∑ k ∈ Finset.range 276, Rm R i k * ((if k = j then 1 else 0) - eps * Dm k j)| ≤ 1 / 1024

lemma invOk_of_check {R : Array ℤ} {eps : ℤ} {Dt : Array RB} (heps : eps = 1 ∨ eps = -1)
    (hD : ∀ i < 276, ∀ k < 276, (aget Dt (dimF * i + k)).Mem (Dm i k))
    (h : checkInv R eps Dt = true) : InvOk R (eps : ℝ) := by
  have hd : dimF = 276 := rfl
  unfold checkInv at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hcol, hres⟩ := h
  have hcolA : ∀ k < 276, colAbs R k ≤ 33 * 1073741824 := by
    intro k hk
    have h1 := allUpto_spec hcol k (by rw [hd]; exact hk)
    rw [decide_eq_true_iff, aget_memo _ (by rw [hd]; exact hk)] at h1
    exact h1
  have hcolR : ∀ k, ((colAbs R k : ℤ) : ℝ) = ∑ i ∈ Finset.range 276, |Rm R i k| * 2 ^ 30 := by
    intro k
    unfold colAbs
    rw [sumInt_eq, Int.cast_sum, hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_natCast, RB.abs_natAbs_cast]
    unfold Rm
    rw [hd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30),
      div_mul_cancel₀ _ (by positivity)]
  have hnorm : ∀ k < 276, ∑ i ∈ Finset.range 276, |Rm R i k| ≤ 33 := by
    intro k hk
    have h1 : ((colAbs R k : ℤ) : ℝ) ≤ ((33 * 1073741824 : ℤ) : ℝ) := by
      exact_mod_cast hcolA k hk
    rw [hcolR, ← Finset.sum_mul] at h1
    have e : ((33 * 1073741824 : ℤ) : ℝ) = 33 * 2 ^ 30 := by norm_num
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  refine ⟨hnorm, fun j hj => ?_⟩
  have hj' : j < dimF := by rw [hd]; exact hj
  have h1 := allUpto_spec hres j hj'
  rw [decide_eq_true_iff] at h1
  set Mm : ℕ → ℤ := fun k => (if k = j then unit else 0) - eps * (aget Dt (dimF * k + j)).mid
    with hMm
  have hM : ∀ k < dimF, aget (aget (memo dimF fun k => memo dimF fun j =>
      (if k = j then unit else 0) - eps * (aget Dt (dimF * k + j)).mid) k) j = Mm k := by
    intro k hk
    rw [aget_memo _ hk, aget_memo _ hj']
  have hcR : ∀ k < dimF, aget (memo dimF (colAbs R)) k = colAbs R k := fun k hk => aget_memo _ hk
  set res : ℕ → ℤ := fun i => (if i = j then unit * 1073741824 else 0) -
    ∑ k ∈ Finset.range 276, R.getD (dimF * i + k) 0 * Mm k with hresd
  have h2 : (∑ i ∈ Finset.range 276, ((res i).natAbs : ℤ)) +
      (∑ k ∈ Finset.range 276, colAbs R k * ((aget Dt (dimF * k + j)).rad : ℤ)) ≤
      unit * 1048576 := by
    have e1 : (sumInt (fun i => (((if i = j then unit * 1073741824 else 0) -
        sumInt (fun k => R.getD (dimF * i + k) 0 * aget (aget (memo dimF fun k => memo dimF fun j =>
          (if k = j then unit else 0) - eps * (aget Dt (dimF * k + j)).mid) k) j) dimF).natAbs :
          ℤ)) dimF) = ∑ i ∈ Finset.range 276, ((res i).natAbs : ℤ) := by
      rw [sumInt_eq]
      refine Finset.sum_congr (by rw [hd]) fun i _ => ?_
      have hinner : sumInt (fun k => R.getD (dimF * i + k) 0 *
          aget (aget (memo dimF fun k => memo dimF fun j =>
            (if k = j then unit else 0) - eps * (aget Dt (dimF * k + j)).mid) k) j) dimF =
          ∑ k ∈ Finset.range 276, R.getD (dimF * i + k) 0 * Mm k := by
        rw [sumInt_eq, hd]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← hd, hM k (by rw [hd]; exact Finset.mem_range.mp hk)]
      rw [hinner]
    have e2 : (sumInt (fun k => aget (memo dimF (colAbs R)) k *
        ((aget Dt (dimF * k + j)).rad : ℤ)) dimF) =
        ∑ k ∈ Finset.range 276, colAbs R k * ((aget Dt (dimF * k + j)).rad : ℤ) := by
      rw [sumInt_eq, hd]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← hd, hcR k (by rw [hd]; exact Finset.mem_range.mp hk)]
    rw [← e1, ← e2]; exact h1
  have h3 : (∑ i ∈ Finset.range 276, |((res i : ℤ) : ℝ)|) +
      (∑ k ∈ Finset.range 276, (∑ i ∈ Finset.range 276, |Rm R i k| * 2 ^ 30) *
        ((aget Dt (dimF * k + j)).rad : ℝ)) ≤ 2 ^ 100 := by
    have h4 : (((∑ i ∈ Finset.range 276, ((res i).natAbs : ℤ)) +
        (∑ k ∈ Finset.range 276, colAbs R k * ((aget Dt (dimF * k + j)).rad : ℤ)) : ℤ) : ℝ) ≤
        ((unit * 1048576 : ℤ) : ℝ) := by exact_mod_cast h2
    have e5 : ((unit * 1048576 : ℤ) : ℝ) = 2 ^ 100 := by
      rw [Int.cast_mul, unit_cast]; norm_num
    rw [e5, Int.cast_add, Int.cast_sum, Int.cast_sum] at h4
    refine le_trans (le_of_eq ?_) h4
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_natCast, RB.abs_natAbs_cast]
    · exact Finset.sum_congr rfl fun k _ => by rw [Int.cast_mul, hcolR, Int.cast_natCast]
  -- entrywise error
  have hent : ∀ i ∈ Finset.range 276,
      |(if i = j then (1 : ℝ) else 0) -
          ∑ k ∈ Finset.range 276, Rm R i k * ((if k = j then 1 else 0) - (eps : ℝ) * Dm k j)| *
        2 ^ 110 ≤
      |((res i : ℤ) : ℝ)| +
        ∑ k ∈ Finset.range 276, |Rm R i k| * 2 ^ 30 * ((aget Dt (dimF * k + j)).rad : ℝ) := by
    intro i _
    set err : ℕ → ℝ := fun k => Dm k j * 2 ^ 80 - ((aget Dt (dimF * k + j)).mid : ℝ) with herr
    have herrb : ∀ k ∈ Finset.range 276, |err k| ≤ ((aget Dt (dimF * k + j)).rad : ℝ) :=
      fun k hk => hD k (Finset.mem_range.mp hk) j hj
    have e : ((if i = j then (1 : ℝ) else 0) -
          ∑ k ∈ Finset.range 276, Rm R i k * ((if k = j then 1 else 0) - (eps : ℝ) * Dm k j)) *
        2 ^ 110 = ((res i : ℤ) : ℝ) +
          (eps : ℝ) * ∑ k ∈ Finset.range 276, Rm R i k * 2 ^ 30 * err k := by
      have hres' : ((res i : ℤ) : ℝ) = (if i = j then (2 : ℝ) ^ 110 else 0) -
          ∑ k ∈ Finset.range 276, (Rm R i k * 2 ^ 30) *
            ((if k = j then (2 : ℝ) ^ 80 else 0) - (eps : ℝ) * ((aget Dt (dimF * k + j)).mid : ℝ))
          := by
        rw [hresd]
        dsimp only
        rw [Int.cast_sub, Int.cast_sum]
        refine congrArg₂ (· - ·) ?_ ?_
        · split
          · rw [Int.cast_mul, unit_cast]; norm_num
          · rw [Int.cast_zero]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Int.cast_mul, hMm]
          dsimp only
          rw [Int.cast_sub, Int.cast_mul eps]
          refine congrArg₂ (· * ·) ?_ (congrArg₂ (· - ·) ?_ rfl)
          · unfold Rm; rw [div_mul_cancel₀ _ (by positivity)]
          · split
            · rw [unit_cast]
            · rw [Int.cast_zero]
      rw [hres', sub_mul, Finset.sum_mul, Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) ?_ ?_
      · split
        · rw [one_mul]
        · rw [zero_mul]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [herr]
        dsimp only
        split <;> ring
    have habs : |(eps : ℝ)| = 1 := by
      rcases heps with h | h <;> rw [h] <;> norm_num
    have h5 : |((res i : ℤ) : ℝ) +
          (eps : ℝ) * ∑ k ∈ Finset.range 276, Rm R i k * 2 ^ 30 * err k| ≤
        |((res i : ℤ) : ℝ)| +
          ∑ k ∈ Finset.range 276, |Rm R i k| * 2 ^ 30 * ((aget Dt (dimF * k + j)).rad : ℝ) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, habs, one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
      exact mul_le_mul_of_nonneg_left (herrb k hk) (by positivity)
    rw [← e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 110)] at h5
    exact h5
  have h6 := Finset.sum_le_sum hent
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at h6
  have h7 : (∑ i ∈ Finset.range 276, ∑ k ∈ Finset.range 276,
        |Rm R i k| * 2 ^ 30 * ((aget Dt (dimF * k + j)).rad : ℝ)) =
      ∑ k ∈ Finset.range 276, (∑ i ∈ Finset.range 276, |Rm R i k| * 2 ^ 30) *
        ((aget Dt (dimF * k + j)).rad : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  rw [h7] at h6
  have h8 := h6.trans h3
  have e9 : (2 : ℝ) ^ 100 = 1 / 1024 * 2 ^ 110 := by
    rw [show (110 : ℕ) = 100 + 10 by rfl, pow_add]; norm_num
  rw [e9] at h8
  exact le_of_mul_le_mul_right h8 (by positivity)

/-! ### Invertibility on `ℝ^276` -/

abbrev Fv := Fin 276 → ℝ

noncomputable def n1 (w : Fv) : ℝ := ∑ i, |w i|

lemma n1_nonneg (w : Fv) : 0 ≤ n1 w := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma n1_add_le (a c : Fv) : n1 (a + c) ≤ n1 a + n1 c := by
  unfold n1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _
lemma n1_sub_le (a c : Fv) : n1 (a - c) ≤ n1 a + n1 c := by
  unfold n1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub _ _
lemma n1_eq_zero {a : Fv} (ha : n1 a ≤ 0) : a = 0 := by
  have h := le_antisymm ha (n1_nonneg a)
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h i (Finset.mem_univ i)
  exact abs_eq_zero.mp this

/-- Column sum bound for the `ℓ¹` operator norm. -/
lemma n1_mat_le (M : Fin 276 → Fin 276 → ℝ) (C : ℝ) (hM : ∀ j, ∑ i, |M i j| ≤ C) (w : Fv) :
    n1 (fun i => ∑ j, M i j * w j) ≤ C * n1 w := by
  unfold n1
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp_rw [abs_mul]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hM j) (abs_nonneg _)

/-- The finite block of `S`. -/
noncomputable def Dlin : Fv →ₗ[ℝ] Fv where
  toFun w i := ∑ j : Fin 276, Dm i j * w j
  map_add' a c := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

lemma inverse_of_invOk {R : Array ℤ} {eps : ℝ} (h : InvOk R eps) :
    ∃ A : Fv →ₗ[ℝ] Fv, (∀ y, A y - eps • Dlin (A y) = y) ∧ (∀ w, A (w - eps • Dlin w) = w) ∧
      ∀ y, n1 (A y) ≤ 34 * n1 y := by
  set L : Fv →ₗ[ℝ] Fv := LinearMap.id - eps • Dlin with hL
  have hLa : ∀ w, L w = w - eps • Dlin w := fun w => rfl
  set Rr : Fv → Fv := fun w i => ∑ j : Fin 276, Rm R i j * w j with hRr
  have hR : ∀ w, n1 (Rr w) ≤ 33 * n1 w := by
    intro w
    refine n1_mat_le (fun i j => Rm R i j) 33 (fun j => ?_) w
    have := h.normR j j.isLt
    rwa [← Fin.sum_univ_eq_sum_range (fun i => |Rm R i j|)] at this
  have hE : ∀ w, n1 (w - Rr (L w)) ≤ 1 / 1024 * n1 w := by
    intro w
    set E : Fin 276 → Fin 276 → ℝ := fun i j => (if i = j then 1 else 0) -
      ∑ k : Fin 276, Rm R i k * ((if k = j then 1 else 0) - eps * Dm k j) with hEd
    have e : w - Rr (L w) = fun i => ∑ j, E i j * w j := by
      funext i
      have h1 : Rr (L w) i =
          ∑ j : Fin 276, (∑ k : Fin 276, Rm R i k * ((if k = j then 1 else 0) - eps * Dm k j)) *
            w j := by
        rw [hRr]
        dsimp only
        have h2 : ∀ k : Fin 276, L w k = ∑ j : Fin 276, ((if k = j then 1 else 0) - eps * Dm k j) *
            w j := by
          intro k
          rw [hLa]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Dlin, LinearMap.coe_mk,
            AddHom.coe_mk, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h2, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [Pi.sub_apply, h1, hEd]
      dsimp only
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [e]
    refine n1_mat_le E (1 / 1024) (fun j => ?_) w
    have h3 := h.resid j j.isLt
    have h4 : ∀ i : Fin 276, E i j = (if (i : ℕ) = j then 1 else 0) -
        ∑ k ∈ Finset.range 276, Rm R i k * ((if k = (j : ℕ) then 1 else 0) - eps * Dm k j) := by
      intro i
      rw [hEd]
      dsimp only
      rw [← Fin.sum_univ_eq_sum_range
        (fun k => Rm R i k * ((if k = (j : ℕ) then 1 else 0) - eps * Dm k j))]
      simp only [Fin.ext_iff]
    simp_rw [h4]
    rwa [Fin.sum_univ_eq_sum_range (fun i => |(if i = (j : ℕ) then (1 : ℝ) else 0) -
      ∑ k ∈ Finset.range 276, Rm R i k * ((if k = (j : ℕ) then 1 else 0) - eps * Dm k j)|)]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun w hw => n1_eq_zero ?_
    have h1 := hE w
    have h2 : Rr (L w) = 0 := by
      rw [hw]; funext i; simp [hRr]
    rw [h2, sub_zero] at h1
    have := n1_nonneg w
    linarith
  set e : Fv ≃ₗ[ℝ] Fv := LinearEquiv.ofInjectiveEndo L hinj with he
  have hee : ∀ w, e w = L w := fun w => rfl
  refine ⟨e.symm.toLinearMap, fun y => ?_, fun w => ?_, fun y => ?_⟩
  · change L (e.symm y) = y
    rw [← hee, LinearEquiv.apply_symm_apply]
  · change e.symm (L w) = w
    rw [← hee, LinearEquiv.symm_apply_apply]
  · change n1 (e.symm y) ≤ 34 * n1 y
    set w := e.symm y with hw
    have hLw : L w = y := by rw [← hee, hw, LinearEquiv.apply_symm_apply]
    have h1 := hE w
    have h2 := hR y
    rw [hLw] at h1
    have h3 : n1 w ≤ n1 (Rr y) + n1 (w - Rr y) := by
      have := n1_add_le (Rr y) (w - Rr y)
      rwa [add_sub_cancel] at this
    have h4 := n1_nonneg w
    have h5 := n1_nonneg y
    linarith

end LJCheck
