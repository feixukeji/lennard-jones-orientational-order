import LJ.Num.Basic
import LJ.Num.Quad
import LJ.Num.Zeta

/-! The spectral representation of `H = p_a + K p_{a'}` used by the checkers. -/

open Complex Metric
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (b b_pos h h_pos B Pcoeff Node X u v complexU complexV density CardinalData
  Pmoment basisMoment cardinalSeries K directKernel kernelMoment complexLambda complexZ
  lambda z diskCenter)

/-! ### Points -/

noncomputable def tv (q : Quad) (p : ℕ) : ℝ :=
  if p < 6 * q.nq then ((2 * (p / q.nq) + 1 : ℕ) : ℝ) / 12 + qx q (p % q.nq) / 12
  else ((p - 6 * q.nq : ℕ) : ℝ) / 6

noncomputable def wv (q : Quad) (p : ℕ) : ℝ := qw q (p % q.nq) / 12

lemma mem_shift420 (a : ℤ) : (⟨a >>> (340 : ℕ), 1⟩ : RB).Mem ((a : ℝ) / 2 ^ 420) := by
  have e : a >>> (340 : ℕ) = a / 2 ^ 340 := by
    rw [Int.shiftRight_eq_div_pow]; norm_num
  have h := ediv_bounds a (2 ^ 340) (by positivity)
  have e340 : ((2 ^ 340 : ℤ) : ℝ) = 2 ^ 340 := by push_cast; ring
  rw [e340] at h
  have e2 : (a : ℝ) / 2 ^ 420 * 2 ^ 80 = (a : ℝ) / 2 ^ 340 := by
    have : (2 : ℝ) ^ 420 = 2 ^ 340 * 2 ^ 80 := by rw [← pow_add]
    rw [this]; field_simp
  unfold RB.Mem
  dsimp only
  rw [e, e2, abs_of_nonneg h.1]
  exact_mod_cast h.2

lemma mem_nodeX (q : Quad) (i : ℕ) : (nodeX q i).Mem (qx q i) := mem_shift420 _
lemma mem_nodeW (q : Quad) (i : ℕ) : (nodeW q i).Mem (qw q i) := mem_shift420 _

lemma mem_tPt (q : Quad) (p : ℕ) : (tPt q p).Mem (tv q p) := by
  unfold tPt tv
  split
  · refine RB.mem_add ?_ ?_
    · have := RB.mem_ofFrac ((2 * (p / q.nq) + 1 : ℕ) : ℤ) (q := 12) (by norm_num)
      simpa only [Int.cast_natCast, Nat.cast_ofNat] using this
    · exact RB.mem_divNat (by norm_num) (mem_nodeX q _)
  · have := RB.mem_ofFrac ((p - 6 * q.nq : ℕ) : ℤ) (q := 6) (by norm_num)
    simpa only [Int.cast_natCast, Nat.cast_ofNat] using this

lemma mem_wPt (q : Quad) (p : ℕ) : (wPt q p).Mem (wv q p) :=
  RB.mem_divNat (k := 12) (by norm_num) (mem_nodeW q _)

lemma mem_den2 {a : RB} {t : ℝ} (ha : a.Mem t) : (den2 a).Mem (t ^ 2 + h ^ 2) := by
  have h1 := RB.mem_add (RB.mem_mul ha ha) (RB.mem_mul mem_thetaR mem_thetaR)
  rw [sq, sq]
  exact h1

lemma inv_add_I (t : ℝ) : ((t : ℂ) + I * h)⁻¹ =
    ((t : ℂ) - I * h) * (((t ^ 2 + h ^ 2 : ℝ) : ℂ))⁻¹ := by
  have hd : (0 : ℝ) < t ^ 2 + h ^ 2 := by have := h_pos; positivity
  have hdc : (((t ^ 2 + h ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mul_assoc]
  have e : ((t : ℂ) + I * h) * ((t : ℂ) - I * h) = ((t ^ 2 + h ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (-(h : ℂ) ^ 2) * I_sq
  rw [e, mul_inv_cancel₀ hdc]

lemma z_eq_parts (t : ℝ) : z t =
    ((-(B * t * (t ^ 2 + h ^ 2)⁻¹) : ℝ) : ℂ) +
      ((B * h * (t ^ 2 + h ^ 2)⁻¹ - h : ℝ) : ℂ) * I := by
  unfold z
  rw [div_eq_mul_inv, inv_add_I]
  push_cast
  ring

lemma lambda_eq_parts (t : ℝ) : lambda t =
    ((h * (b * (t ^ 2 + h ^ 2))⁻¹ : ℝ) : ℂ) + ((t * (b * (t ^ 2 + h ^ 2))⁻¹ : ℝ) : ℂ) * I := by
  unfold lambda
  rw [div_eq_mul_inv, mul_inv, inv_add_I]
  push_cast
  rw [mul_inv]
  linear_combination (-((b : ℂ)⁻¹ * (h : ℂ) * ((t : ℂ) ^ 2 + (h : ℂ) ^ 2)⁻¹)) * I_sq

lemma mem_zOf {a : RB} {t : ℝ} (ha : a.Mem t) (hp : (den2 a).pos = true) :
    (zOf a).Mem (z t) := by
  have hw := RB.mem_inv (mem_den2 ha) hp
  rw [z_eq_parts]
  exact CB.mem_mk2 (RB.mem_neg (RB.mem_mul (RB.mem_mul mem_BcR ha) hw))
    (RB.mem_sub (RB.mem_mul (RB.mem_mul mem_BcR mem_thetaR) hw) mem_thetaR)

lemma mem_lamOf {a : RB} {t : ℝ} (ha : a.Mem t) (hp : (bR * den2 a).pos = true) :
    (lamOf a).Mem (lambda t) := by
  have hw := RB.mem_inv (RB.mem_mul mem_bR (mem_den2 ha)) hp
  rw [lambda_eq_parts]
  exact CB.mem_mk2 (RB.mem_mul mem_thetaR hw) (RB.mem_mul ha hw)

lemma mem_tBase {a : RB} {t : ℝ} (ha : a.Mem t) :
    (tBase a).Mem (Complex.exp (I * π * t / 8192)) := by
  have h1 := CB.mem_divNat (k := 8192) (by norm_num)
    (CB.mem_mulI (CB.mem_ofRB (RB.mem_mul mem_piR ha)))
  have h2 := mem_cbexp h1
  have e : I * ((π * t : ℝ) : ℂ) / ((8192 : ℕ) : ℂ) = I * π * t / 8192 := by push_cast; ring
  rwa [e] at h2

lemma mem_zBase {a : CB} {w : ℂ} (ha : a.Mem w) :
    (zBase a).Mem (Complex.exp (I * π * w / 8192)) := by
  have h1 := CB.mem_divNat (k := 8192) (by norm_num) (CB.mem_mulI (CB.mem_mulRB mem_piR ha))
  have h2 := mem_cbexp h1
  have e : I * ((π : ℂ) * w) / ((8192 : ℕ) : ℂ) = I * π * w / 8192 := by push_cast; ring
  rwa [e] at h2

/-- `exp(iπ w/8192)^n = exp(iπ w n/8192)`. -/
lemma exp_base_pow (w : ℂ) (n : ℕ) :
    Complex.exp (I * π * w / 8192) ^ n = Complex.exp (I * π * w * ((n : ℂ) / 8192)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

attribute [local irreducible] mkA6 kappaR zetaR

/-! ### The context -/

/-- The enclosures in `PotB` are correct.  The hypothesis is the division check made by
`checkCtx`; it is only needed for the `(12,6)` potential. -/
class PotOk [LJ.Pot] [PotB] : Prop where
  a6 : (zetaR 6 100).pos = true → (PotB.a6).Mem LJ.Pot.B
  a12 : (zetaR 6 100).pos = true → (PotB.a12).Mem LJ.Pot.A
  c1 : (PotB.c1).Mem LJ.Pot.c₁
  d1 : (PotB.d1).Mem LJ.Pot.d₁
  c2 : (PotB.c2).Mem LJ.Pot.c₂
  d2 : (PotB.d2).Mem LJ.Pot.d₂

instance ljPotOk : PotOk where
  a6 h := mem_mkA6 h
  a12 h := by
    have h1 := RB.mem_mul (mem_mkA6 h) (mem_mkA6 h)
    have e : (LJ.aLJ ^ 6)⁻¹ * (LJ.aLJ ^ 6)⁻¹ = (LJ.aLJ ^ 12)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    rwa [e] at h1
  c1 := (by simpa using RB.mem_ofFrac 19 (q := 10) (by norm_num) :
    (RB.ofFrac 19 10).Mem ((19 : ℝ) / 10))
  d1 := (by simpa using RB.mem_ofInt 8 : (RB.ofInt 8).Mem (8 : ℝ))
  c2 := (by simpa using RB.mem_ofInt 4 : (RB.ofInt 4).Mem (4 : ℝ))
  d2 := (by simpa [neg_div] using RB.mem_ofFrac (-39) (q := 10) (by norm_num) :
    (RB.ofFrac (-39) 10).Mem ((-39 : ℝ) / 10))

structure CtxOk (q : Quad) : Prop where
  quad : QuadOk q
  z12 : (zetaR 6 100).pos = true
  den : ∀ p < nPt q, (den2 (tPt q p)).pos = true ∧ (bR * den2 (tPt q p)).pos = true

lemma ctxOk_of_check (s : String) (h1 : checkQuad s = true) (h2 : checkCtx (parseQuad s) = true) :
    CtxOk (parseQuad s) := by
  unfold checkCtx at h2
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨⟨_, hz⟩, _⟩, hall⟩ := h2
  refine ⟨quadOk_of_check s h1, hz, fun p hp => ?_⟩
  have := allUpto_spec hall p hp
  rwa [Bool.and_eq_true] at this

set_option linter.unusedSectionVars false
variable [LJ.Pot] [PotB] [PotOk]

section ctx

variable {q : Quad} (ok : CtxOk q)

lemma nPt_eq (ok : CtxOk q) : nPt q = 1087 := by rw [nPt, ok.quad.nq]

lemma mkCtx_nq : (mkCtx q).nq = q.nq := rfl
lemma mkCtx_npt : (mkCtx q).npt = nPt q := rfl

lemma get_t {p : ℕ} (hp : p < nPt q) : aget (mkCtx q).t p = tPt q p := by
  unfold mkCtx; dsimp only; rw [aget_memo _ hp]

lemma mem_t {p : ℕ} (hp : p < nPt q) : (aget (mkCtx q).t p).Mem (tv q p) := by
  rw [get_t hp]; exact mem_tPt q p

lemma mem_w {p : ℕ} (hp : p < 6 * q.nq) : (aget (mkCtx q).w p).Mem (wv q p) := by
  have e : aget (mkCtx q).w p = wPt q p := by
    unfold mkCtx; dsimp only; rw [aget_memo _ hp]
  rw [e]; exact mem_wPt q p

lemma get_z {p : ℕ} (hp : p < nPt q) : aget (mkCtx q).z p = zOf (tPt q p) := by
  unfold mkCtx; dsimp only; rw [aget_memo _ hp, aget_memo _ hp]

include ok in
lemma mem_z {p : ℕ} (hp : p < nPt q) : (aget (mkCtx q).z p).Mem (z (tv q p)) := by
  rw [get_z hp]; exact mem_zOf (mem_tPt q p) (ok.den p hp).1

include ok in
lemma mem_lam {p : ℕ} (hp : p < nPt q) : (aget (mkCtx q).lam p).Mem (lambda (tv q p)) := by
  have e : aget (mkCtx q).lam p = lamOf (tPt q p) := by
    unfold mkCtx; dsimp only; rw [aget_memo _ hp, aget_memo _ hp]
  rw [e]; exact mem_lamOf (mem_tPt q p) (ok.den p hp).2

lemma mem_tTab {p j : ℕ} (hp : p < nPt q) (hj : j ≤ 22) :
    (aget (aget (mkCtx q).tTab p) j).Mem (Complex.exp (I * π * tv q p / 8192) ^ (2 ^ j)) := by
  have e : aget (mkCtx q).tTab p = sqTab (tBase (tPt q p)) 22 := by
    unfold mkCtx; dsimp only; rw [aget_memo _ hp, aget_memo _ hp]
  rw [e]
  exact mem_sqTab (mem_tBase (mem_tPt q p)) hj

include ok in
lemma mem_zTab {p j : ℕ} (hp : p < nPt q) (hj : j ≤ 22) :
    (aget (aget (mkCtx q).zTab p) j).Mem
      (Complex.exp (I * π * z (tv q p) / 8192) ^ (2 ^ j)) := by
  have e : aget (mkCtx q).zTab p = sqTab (zBase (zOf (tPt q p))) 22 := by
    unfold mkCtx; dsimp only; rw [aget_memo _ hp, aget_memo _ hp, aget_memo _ hp]
  rw [e]
  exact mem_sqTab (mem_zBase (mem_zOf (mem_tPt q p) (ok.den p hp).1)) hj

include ok in
lemma mem_a6 : (mkCtx q).a6.Mem LJ.Pot.B := PotOk.a6 ok.z12

include ok in
lemma mem_a12 : (mkCtx q).a12.Mem LJ.Pot.A := PotOk.a12 ok.z12

lemma mem_kappa : (mkCtx q).kappa.Mem LJ.kappa := mem_kappaR

lemma get_A {j r : ℕ} (hj : j < 6) (hr : r < 12) : aget (mkCtx q).A (12 * j + r) = Acoef j r := by
  unfold mkCtx; dsimp only; rw [aget_memo _ (by omega : 12 * j + r < 72)]
  congr 1 <;> omega

lemma get_Bc {j r : ℕ} (hj : j < 6) (hr : r < 12) : aget (mkCtx q).Bc (12 * j + r) = Bcoef j r := by
  unfold mkCtx; dsimp only; rw [aget_memo _ (by omega : 12 * j + r < 72)]
  congr 1 <;> omega

lemma mem_ph {p k : ℕ} (hp : p < 6 * q.nq) (hk : k < 139) :
    (aget (aget (mkCtx q).ph p) k).Mem (Complex.exp (-I * π * tv q p * n0Nat k)) := by
  have hp' : p < nPt q := by unfold nPt; omega
  have e : aget (mkCtx q).ph p = phaseRow (tBase (tPt q p)) := by
    unfold mkCtx; dsimp only; rw [aget_memo _ hp, aget_memo _ hp']
  rw [e]
  unfold phaseRow
  dsimp only
  rw [aget_memo _ hk]
  have hn := n0Nat_le k hk
  have h1 := mem_powBits (tab := sqTab (tBase (tPt q p)) 22) (len := 23)
    (z := Complex.exp (I * π * tv q p / 8192))
    (fun j hj => mem_sqTab (mem_tBase (mem_tPt q p)) (by omega)) 22 0 (8192 * n0Nat k)
    (by norm_num) (by omega)
  have h2 := CB.mem_conj h1
  have e2 : (starRingEnd ℂ) (Complex.exp (I * π * tv q p / 8192) ^ (2 ^ 0 * (8192 * n0Nat k))) =
      Complex.exp (-I * π * tv q p * n0Nat k) := by
    rw [exp_base_pow, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    push_cast
    ring
  rwa [e2] at h2

end ctx

/-! ### Coefficient data -/

noncomputable def cR (p : CardinalData) (k : ℕ) (co : Coef) : ℝ :=
  if k = 0 then p.c₀ else (co.c.getD k 0 : ℝ) / 2 ^ 80
noncomputable def dR' (p : CardinalData) (k : ℕ) (co : Coef) : ℝ :=
  if k = 0 then p.d₀ else (co.d.getD k 0 : ℝ) / 2 ^ 80

/-- The reference coefficients as an element of `ℓ¹`. -/
noncomputable def xref (co : Coef) : X :=
  ∑ k ∈ Finset.range 138,
    (lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, false)
        ((co.c.getD (k + 1) 0 : ℝ) / 2 ^ 80) +
     lp.single (E := fun _ : Node × Bool => ℝ) 1 (node k, true)
        ((co.d.getD (k + 1) 0 : ℝ) / 2 ^ 80))

/-- `L` encloses the extra coordinates of `p`, whose node coefficients are the reference list. -/
structure Rep (L : ListD) (p : CardinalData) : Prop where
  C : L.C.Mem p.C
  c0 : L.c0.Mem p.c₀
  d0 : L.d0.Mem p.d₀
  x : p.x = xref L.co

lemma rep1 (co : Coef) : Rep (list1 co) (LJ.data1 (xref co)) := by
  refine ⟨?_, PotOk.c1, PotOk.d1, rfl⟩
  have := RB.mem_ofFrac (-1) (q := 2) (by norm_num)
  simpa [list1, LJ.data1, neg_div] using this

lemma rep2 (co : Coef) : Rep (list2 co) (LJ.data2 (xref co)) := by
  refine ⟨?_, PotOk.c2, PotOk.d2, rfl⟩
  have := RB.mem_ofFrac 1 (q := 2) (by norm_num)
  simpa [list2, LJ.data2] using this

lemma mem_coefC {L : ListD} {p : CardinalData} (hr : Rep L p) (k : ℕ) :
    (coefC L k).Mem (cR p k L.co) := by
  unfold coefC cR
  split
  · exact hr.c0
  · unfold RB.Mem; dsimp only; rw [div_mul_cancel₀ _ (by positivity)]; simp

lemma mem_coefD {L : ListD} {p : CardinalData} (hr : Rep L p) (k : ℕ) :
    (coefD L k).Mem (dR' p k L.co) := by
  unfold coefD dR'
  split
  · exact hr.d0
  · unfold RB.Mem; dsimp only; rw [div_mul_cancel₀ _ (by positivity)]; simp

lemma density_single (ni : Node × Bool) (a : ℝ) (j : ℕ) (t : ℝ) :
    density (OAI.SharpPlanar.positiveData
      (lp.single (E := fun _ : Node × Bool => ℝ) 1 ni a)) j t =
      (a : ℂ) * (if ni.2 then v ni.1.val j t else u ni.1.val j t) := by
  obtain ⟨n, i⟩ := ni
  unfold density OAI.SharpPlanar.positiveData
  dsimp only
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  rw [tsum_eq_single n]
  · cases i <;> simp [lp.single_apply, Pi.single_apply]
  · intro m hm
    cases i <;> simp [lp.single_apply, Pi.single_apply, Prod.ext_iff, hm]

lemma density_positive_zero (j : ℕ) (t : ℝ) :
    density (OAI.SharpPlanar.positiveData 0) j t = 0 := by
  unfold density OAI.SharpPlanar.positiveData
  dsimp only
  simp only [lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, tsum_zero]

lemma density_positive_sum (s : Finset ℕ) (f : ℕ → X) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    density (OAI.SharpPlanar.positiveData (∑ k ∈ s, f k)) j t =
      ∑ k ∈ s, density (OAI.SharpPlanar.positiveData (f k)) j t := by
  induction s using Finset.induction_on with
  | empty => simpa using density_positive_zero j t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      OAI.SharpPlanar.density_positive_add _ _ j ht, ih]

lemma density_rep (p : CardinalData) (co : Coef) (hx : p.x = xref co) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    density p j t = ∑ k ∈ Finset.range 139,
      ((cR p k co : ℂ) * u (n0Nat k) j t + (dR' p k co : ℂ) * v (n0Nat k) j t) := by
  have e : density p j t = (p.c₀ : ℂ) * u 0 j t + (p.d₀ : ℂ) * v 0 j t +
      density (OAI.SharpPlanar.positiveData p.x) j t := by
    unfold density OAI.SharpPlanar.positiveData
    dsimp only
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
  rw [e, hx]
  unfold xref
  rw [density_positive_sum _ _ _ ht, Finset.sum_range_succ' _ 138, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [OAI.SharpPlanar.density_positive_add _ _ j ht, density_single, density_single]
    simp [cR, dR', n0Nat, node]

/-! ### Masses -/

section mass

variable {q : Quad} (ok : CtxOk q) {L : ListD} {p : CardinalData}

include ok in
lemma pt_range {i : ℕ} (hi : i < 6 * q.nq) :
    i / q.nq < 6 ∧ i % q.nq < 180 ∧ tv q i = (diskCenter (i / q.nq)) + qx q (i % q.nq) / 12 := by
  have hn := ok.quad.nq
  refine ⟨?_, ?_, ?_⟩
  · rw [hn] at hi ⊢; omega
  · rw [hn]; exact Nat.mod_lt _ (by norm_num)
  · unfold tv diskCenter
    rw [if_pos hi]
    push_cast
    ring

include ok in
lemma tv_mem_Icc {i : ℕ} (hi : i < 6 * q.nq) : tv q i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hj, hm, e⟩ := pt_range ok hi
  have hx := abs_le.mp (ok.quad.node_le _ hm)
  have hj0 : (0 : ℝ) ≤ ((i / q.nq : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj5 : ((i / q.nq : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : i / q.nq ≤ 5)
  rw [e]; unfold diskCenter
  constructor <;> linarith [hx.1, hx.2]

include ok in
lemma mem_uCoef {i r : ℕ} (hi : i < 6 * q.nq) (hr : r < 12) :
    (uCoef (mkCtx q) i r).Mem (-2 * (π : ℂ) ^ 2 *
      (Aex (i / q.nq) r - (tv q i : ℂ) * Bex (i / q.nq) r)) := by
  have hj := (pt_range ok hi).1
  have hi' : i < nPt q := by unfold nPt; omega
  unfold uCoef
  rw [mkCtx_nq, get_A hj hr, get_Bc hj hr]
  have h1 := CB.mem_sub (mem_Acoef (i / q.nq) r)
    (CB.mem_mulRB (mem_t (q := q) hi') (mem_Bcoef (i / q.nq) r))
  have h2 := CB.mem_mulRB (RB.mem_mulInt (-2) (RB.mem_mul mem_piR mem_piR)) h1
  have e : ((((-2 : ℤ) : ℝ) * (π * π) : ℝ) : ℂ) = -2 * (π : ℂ) ^ 2 := by push_cast; ring
  rw [e] at h2
  exact h2

include ok in
lemma mem_vCoef {i r : ℕ} (hi : i < 6 * q.nq) (hr : r < 12) :
    (vCoef (mkCtx q) i r).Mem (2 * I * π * Bex (i / q.nq) r) := by
  have hj := (pt_range ok hi).1
  unfold vCoef
  rw [mkCtx_nq, get_Bc hj hr]
  have h1 := CB.mem_mulI (CB.mem_mulRB (RB.mem_mulInt 2 mem_piR) (mem_Bcoef (i / q.nq) r))
  have e : I * ((((2 : ℤ) : ℝ) * π : ℝ) * Bex (i / q.nq) r) = 2 * I * π * Bex (i / q.nq) r := by
    push_cast; ring
  rwa [e] at h1

include ok in
/-- The phase table times the residue coefficient is `u`. -/
lemma mem_ph_u {i k : ℕ} (hi : i < 6 * q.nq) (hk : k < 139) :
    ((aget (aget (mkCtx q).ph i) k) * uCoef (mkCtx q) i (n0Nat k % 12)).Mem
      (u (n0Nat k) (i / q.nq) (tv q i)) := by
  have h := CB.mem_mul (mem_ph hi hk) (mem_uCoef ok hi (Nat.mod_lt (n0Nat k) (by norm_num)))
  have e : u (n0Nat k) (i / q.nq) (tv q i) = Complex.exp (-I * π * tv q i * n0Nat k) *
      (-2 * (π : ℂ) ^ 2 * (Aex (i / q.nq) (n0Nat k % 12) -
        (tv q i : ℂ) * Bex (i / q.nq) (n0Nat k % 12))) := by
    rw [← OAI.SharpPlanar.complexU_real, complexU_eq _ _ (pt_range ok hi).1]
    ring
  rw [e]; exact h

include ok in
lemma mem_ph_v {i k : ℕ} (hi : i < 6 * q.nq) (hk : k < 139) :
    ((aget (aget (mkCtx q).ph i) k) * vCoef (mkCtx q) i (n0Nat k % 12)).Mem
      (v (n0Nat k) (i / q.nq) (tv q i)) := by
  have h := CB.mem_mul (mem_ph hi hk) (mem_vCoef ok hi (Nat.mod_lt (n0Nat k) (by norm_num)))
  have e : v (n0Nat k) (i / q.nq) (tv q i) = Complex.exp (-I * π * tv q i * n0Nat k) *
      (2 * I * π * Bex (i / q.nq) (n0Nat k % 12)) := by
    rw [← OAI.SharpPlanar.complexV_real, complexV_eq _ _ (pt_range ok hi).1]
    ring
  rw [e]; exact h

include ok in
lemma mem_dens (hr : Rep L p) {i : ℕ} (hi : i < 6 * q.nq) :
    (dens (mkCtx q) L i).Mem (density p (i / q.nq) (tv q i)) := by
  rw [density_rep p L.co hr.x _ (tv_mem_Icc ok hi)]
  unfold dens
  refine mem_sumCB fun k hk => ?_
  have h12 : n0Nat k % 12 < 12 := Nat.mod_lt _ (by norm_num)
  rw [aget_memo _ h12, aget_memo _ h12]
  have hph := mem_ph hi hk
  have h := CB.mem_mul hph (CB.mem_add
    (CB.mem_mulRB (mem_coefC hr k) (mem_uCoef ok hi h12))
    (CB.mem_mulRB (mem_coefD hr k) (mem_vCoef ok hi h12)))
  have e : (cR p k L.co : ℂ) * u (n0Nat k) (i / q.nq) (tv q i) +
      (dR' p k L.co : ℂ) * v (n0Nat k) (i / q.nq) (tv q i) =
      Complex.exp (-I * π * tv q i * n0Nat k) *
        ((cR p k L.co : ℂ) * (-2 * (π : ℂ) ^ 2 * (Aex (i / q.nq) (n0Nat k % 12) -
            (tv q i : ℂ) * Bex (i / q.nq) (n0Nat k % 12))) +
          (dR' p k L.co : ℂ) * (2 * I * π * Bex (i / q.nq) (n0Nat k % 12))) := by
    rw [← OAI.SharpPlanar.complexU_real, complexU_eq _ _ (pt_range ok hi).1,
      ← OAI.SharpPlanar.complexV_real, complexV_eq _ _ (pt_range ok hi).1]
    ring
  rw [e]; exact h

noncomputable def massv (q : Quad) (p : CardinalData) (i : ℕ) : ℂ :=
  (wv q i : ℂ) * density p (i / q.nq) (tv q i)

include ok in
lemma mem_mass (hr : Rep L p) {i : ℕ} (hi : i < 6 * q.nq) :
    (mass (mkCtx q) L i).Mem (massv q p i) :=
  CB.mem_mulRB (mem_w hi) (mem_dens ok hr hi)

end mass

end LJCheck
