import LJ.Num.Expint

/-! The targets `T₁` and `-T₂ = e^{πθy} V̂_L(y)`: their jets and the checkers computing them. -/

open MeasureTheory Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h h_pos b b_pos)
open LJ (aLJ kappa tau0 VS VL VLhat VLhat' T1 T1' T2 T2' Lpoly expSum)

attribute [local irreducible] mkA6 kappaR zetaR

set_option linter.unusedSectionVars false
variable [LJ.Pot] [PotB] [PotOk]

/-! ### `T₁` -/

/-- Coefficient of `s^{-q}` in `Lpoly`. -/
noncomputable def coefR (q : ℕ) : ℝ :=
  match q with
  | 6 => LJ.Pot.A
  | 5 => LJ.Pot.A * kappa
  | 4 => LJ.Pot.A * (kappa * kappa) / 2
  | 3 => LJ.Pot.A * (kappa * kappa * kappa) / 6 - 2 * LJ.Pot.B
  | 2 => LJ.Pot.A * (kappa * kappa * kappa * kappa) / 24 - 2 * (LJ.Pot.B * kappa)
  | 1 => LJ.Pot.A * (kappa * kappa * kappa * kappa * kappa) / 120 -
      LJ.Pot.B * (kappa * kappa)
  | _ => 0

noncomputable def rate : ℝ := kappa - π * h

lemma rate_pos : 0 < rate := LJ.rate_pos

noncomputable def EJ (j : ℕ) (s : ℝ) : ℝ := (-rate) ^ j / (j.factorial : ℝ) * Real.exp (-rate * s)

noncomputable def LqJ (q l : ℕ) (s : ℝ) : ℝ :=
  (-1) ^ l * ((q + l - 1).choose l : ℝ) * (s ^ (q + l))⁻¹

noncomputable def LJ_ (l : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 6, coefR (i + 1) * LqJ (i + 1) l s

noncomputable def T1J (k : ℕ) (s : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), EJ j s * LJ_ (k - j) s

lemma isJet_EJ : IsJet EJ := by
  intro j s _
  have hd : HasDerivAt (fun s => Real.exp (-rate * s)) (Real.exp (-rate * s) * (-rate)) s := by
    have := ((hasDerivAt_id s).const_mul (-rate)).exp
    simpa using this
  refine (hd.const_mul ((-rate) ^ j / (j.factorial : ℝ))).congr_deriv ?_
  unfold EJ
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma isJet_LqJ {q : ℕ} (hq : 1 ≤ q) : IsJet (LqJ q) := by
  intro l s hs
  have hd := (hasDerivAt_zpow (-((q + l : ℕ) : ℤ)) s (Or.inl hs.ne'))
  have e1 : (fun s : ℝ => s ^ (-((q + l : ℕ) : ℤ))) = fun s => (s ^ (q + l))⁻¹ := by
    funext x; rw [zpow_neg, zpow_natCast]
  rw [e1] at hd
  refine (hd.const_mul ((-1 : ℝ) ^ l * ((q + l - 1).choose l : ℝ))).congr_deriv ?_
  unfold LqJ
  have e2 : -((q + l : ℕ) : ℤ) - 1 = -((q + (l + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [e2, zpow_neg, zpow_natCast]
  have hc : (q + l) * (q + l - 1).choose l = (q + (l + 1) - 1).choose (l + 1) * (l + 1) := by
    have h := Nat.add_one_mul_choose_eq (q + l - 1) l
    have e3 : q + l - 1 + 1 = q + l := by omega
    have e4 : q + (l + 1) - 1 = q + l := by omega
    rw [e3] at h
    rw [e4]; exact h
  have hc' : ((q : ℝ) + l) * ((q + l - 1).choose l : ℝ) =
      ((q + (l + 1) - 1).choose (l + 1) : ℝ) * ((l : ℝ) + 1) := by exact_mod_cast hc
  push_cast
  rw [pow_succ (-1 : ℝ) l]
  linear_combination (-((-1 : ℝ) ^ l) * (s ^ (q + (l + 1)))⁻¹) * hc'

lemma isJet_LJ : IsJet LJ_ := by
  intro l s hs
  have h : HasDerivAt (fun s => ∑ i ∈ Finset.range 6, coefR (i + 1) * LqJ (i + 1) l s)
      (∑ i ∈ Finset.range 6, coefR (i + 1) * (((l : ℝ) + 1) * LqJ (i + 1) (l + 1) s)) s :=
    HasDerivAt.fun_sum fun i _ => (isJet_LqJ (Nat.succ_pos i) l s hs).const_mul _
  refine h.congr_deriv ?_
  unfold LJ_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma isJet_T1J : IsJet T1J := isJet_EJ.mul isJet_LJ

lemma Lpoly_eq {s : ℝ} (hs : s ≠ 0) :
    Lpoly s = ∑ i ∈ Finset.range 6, coefR (i + 1) * (s ^ (i + 1))⁻¹ := by
  have t : tau0 = kappa := rfl
  simp only [Lpoly, expSum, coefR, Finset.sum_range_succ, Finset.sum_range_zero, t]
  norm_num [Nat.factorial]
  field_simp
  ring

lemma T1J_zero {s : ℝ} (hs : s ≠ 0) : T1J 0 s = T1 s := by
  unfold T1J T1
  rw [LJ.VS_eq hs, Finset.sum_range_one]
  have e : LJ_ 0 s = Lpoly s := by
    rw [Lpoly_eq hs]
    unfold LJ_ LqJ
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [Nat.sub_zero, e]
  unfold EJ
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ← mul_assoc,
    ← Real.exp_add]
  congr 2
  unfold rate
  have t : tau0 = kappa := rfl
  rw [t]; ring

lemma hasDerivAt_T1 {s : ℝ} (hs : s ≠ 0) : HasDerivAt T1 (T1' s) s := by
  have h1 := (LJ.hasDerivAt_W hs).sub (LJ.hasDerivAt_VL s)
  have h2 := (LJ.hasDerivAt_exp_lin (π * h) s).mul h1
  exact h2

lemma T1J_one {s : ℝ} (hs : 0 < s) : T1J 1 s = T1' s := by
  have h1 := isJet_T1J 0 s hs
  simp only [Nat.cast_zero, zero_add, one_mul] at h1
  have h2 := (hasDerivAt_T1 hs.ne').congr_of_eventuallyEq (f := T1) (f₁ := T1J 0) (by
    filter_upwards [isOpen_ne.mem_nhds hs.ne'] with x hx
    exact T1J_zero hx)
  exact h1.unique h2

/-! ### The computed jet of `T₁` -/

section t1

variable {q : Quad} (ok : CtxOk q)

include ok in
lemma mem_coefL (i : ℕ) (hi : i < 6) : (coefL (mkCtx q) (i + 1)).Mem (coefR (i + 1)) := by
  have a12 := mem_a12 ok
  have a6 := mem_a6 ok
  have k : (mkCtx q).kappa.Mem kappa := mem_kappa
  have dv : ∀ {a : RB} {x : ℝ} (n : ℕ), 0 < n → a.Mem x → (a.divNat n).Mem (x / n) :=
    fun n hn h => RB.mem_divNat hn h
  have two : ∀ {a : RB} {x : ℝ}, a.Mem x → (RB.mulInt 2 a).Mem (2 * x) := by
    intro a x h
    have := RB.mem_mulInt 2 h
    simpa using this
  interval_cases i
  · unfold coefL coefR
    exact RB.mem_sub (dv 120 (by norm_num) (RB.mem_mul a12
      (RB.mem_mul (RB.mem_mul (RB.mem_mul (RB.mem_mul k k) k) k) k)))
      (RB.mem_mul a6 (RB.mem_mul k k))
  · unfold coefL coefR
    exact RB.mem_sub (dv 24 (by norm_num) (RB.mem_mul a12
      (RB.mem_mul (RB.mem_mul (RB.mem_mul k k) k) k))) (two (RB.mem_mul a6 k))
  · unfold coefL coefR
    exact RB.mem_sub (dv 6 (by norm_num) (RB.mem_mul a12 (RB.mem_mul (RB.mem_mul k k) k)))
      (two a6)
  · unfold coefL coefR
    exact dv 2 (by norm_num) (RB.mem_mul a12 (RB.mem_mul k k))
  · unfold coefL coefR
    exact RB.mem_mul a12 k
  · unfold coefL coefR
    exact a12

end t1

lemma mem_powR {a : RB} {x : ℝ} (ha : a.Mem x) (n : ℕ) : (powR a n).Mem (x ^ n) := by
  unfold powR
  induction n with
  | zero => simpa [iterFn] using RB.mem_ofInt 1
  | succ n ih =>
    rw [iterFn, pow_succ]
    exact RB.mem_mul ih ha

lemma mem_negPowSeq {a x : RB} {α y : ℝ} (ha : a.Mem α) (hx : x.Mem y) {q l : ℕ} (hq : 1 ≤ q)
    (hl : l ≤ 23) :
    (aget (negPowSeq a x q) l).Mem (α * y ^ l * ((q + l - 1).choose l : ℝ)) := by
  unfold negPowSeq
  rw [aget_iterArr _ _ hl]
  clear hl
  induction l with
  | zero => simpa [iterFn] using ha
  | succ l ih =>
    rw [iterFn]
    have h := RB.mem_divNat (k := l + 1) (Nat.succ_pos l)
      (RB.mem_mulInt ((q + l : ℕ) : ℤ) (RB.mem_mul ih hx))
    have hc : (q + l) * (q + l - 1).choose l = (q + (l + 1) - 1).choose (l + 1) * (l + 1) := by
      have h := Nat.add_one_mul_choose_eq (q + l - 1) l
      have e3 : q + l - 1 + 1 = q + l := by omega
      have e4 : q + (l + 1) - 1 = q + l := by omega
      rw [e3] at h
      rw [e4]; exact h
    have hc' : ((q : ℝ) + l) * ((q + l - 1).choose l : ℝ) =
        ((q + (l + 1) - 1).choose (l + 1) : ℝ) * ((l : ℝ) + 1) := by exact_mod_cast hc
    have e : α * y ^ (l + 1) * ((q + (l + 1) - 1).choose (l + 1) : ℝ) =
        (((q + l : ℕ) : ℤ) : ℝ) * (α * y ^ l * ((q + l - 1).choose l : ℝ) * y) /
          ((l + 1 : ℕ) : ℝ) := by
      have h2 : ((l : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.cast_add l 1, Nat.cast_one, eq_div_iff h2, pow_succ, Int.cast_natCast, Nat.cast_add]
      linear_combination (-(α * y ^ l * y)) * hc'
    rw [e]; exact h

section t1jet

variable {q : Quad} (ok : CtxOk q)

include ok in
lemma mem_rate : (rateR (mkCtx q)).Mem rate :=
  RB.mem_sub mem_kappa (RB.mem_mul mem_piR mem_thetaR)

include ok in
lemma mem_t1Jet {cn rn K k : ℕ} (hcn : 0 < cn) (hk : k < K) (hK : K ≤ 24) :
    (aget (t1Jet (mkCtx q) cn rn K) k).Mem
      (T1J k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  set c : ℝ := (cn : ℝ) / 8192 with hcd
  set ρ : ℝ := (rn : ℝ) / 8192 with hρd
  have hcn' : (0 : ℝ) < cn := by exact_mod_cast hcn
  have hcm : (RB.ofFrac (cn : ℤ) 8192).Mem c := mem_frac8192 cn
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have hcinv : (RB.ofFrac 8192 cn).Mem c⁻¹ := by
    have := RB.mem_ofFrac 8192 hcn
    rw [hcd, inv_div]; simpa using this
  have hratio : (RB.ofFrac (rn : ℤ) cn).Mem (ρ / c) := by
    have := mem_ofFrac_nat rn cn hcn
    have e : ρ / c = (rn : ℝ) / cn := by rw [hρd, hcd]; field_simp
    rw [e]; exact this
  have hr := mem_rate ok
  have hE0 := mem_rbexp (RB.mem_neg (RB.mem_mul hr hcm))
  have hEg := RB.mem_neg (RB.mem_mul hr hρm)
  clear hcd hρd
  clear_value c ρ
  unfold t1Jet
  dsimp only
  rw [aget_memo _ hk]
  have e : T1J k c * ρ ^ k = ∑ j ∈ Finset.range (k + 1),
      (EJ j c * ρ ^ j) * (LJ_ (k - j) c * ρ ^ (k - j)) := by
    unfold T1J
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : ρ ^ k = ρ ^ j * ρ ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
    rw [this]; ring
  rw [e]
  refine mem_sumRB fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp hj
  refine RB.mem_mul ?_ ?_
  · have h := mem_expSeq hE0 hEg (j := j) (by omega)
    have e2 : Real.exp (-(rate * c)) * (-(rate * ρ)) ^ j / (j.factorial : ℝ) = EJ j c * ρ ^ j := by
      unfold EJ
      have : (-(rate * ρ)) ^ j = (-rate) ^ j * ρ ^ j := by rw [← mul_pow, neg_mul]
      rw [this, neg_mul]; ring
    rwa [e2] at h
  · have hl : k - j < 24 := by omega
    rw [aget_memo _ hl]
    have e3 : LJ_ (k - j) c * ρ ^ (k - j) =
        ∑ i ∈ Finset.range 6, coefR (i + 1) * c⁻¹ ^ (i + 1) * (-(ρ / c)) ^ (k - j) *
          ((i + 1 + (k - j) - 1).choose (k - j) : ℝ) := by
      unfold LJ_ LqJ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_pow (ρ / c), div_pow, inv_pow]
      rw [show (c ^ (i + 1 + (k - j)))⁻¹ = (c ^ (i + 1))⁻¹ * (c ^ (k - j))⁻¹ by
        rw [pow_add, mul_inv]]
      ring
    rw [e3]
    refine mem_sumRB fun i hi => ?_
    rw [aget_memo _ hi]
    exact mem_negPowSeq (RB.mem_mul (mem_coefL ok i hi) (mem_powR hcinv (i + 1)))
      (RB.mem_neg hratio) (Nat.succ_pos i) (by omega)

include ok in
lemma t1Rem_bound {cn rn K : ℕ} (hrc : rn < cn) (hK : K ≤ 23) {x : ℝ}
    (hx : ((cn - rn : ℕ) : ℝ) / 8192 ≤ x) :
    |T1J K x| * ((rn : ℝ) / 8192) ^ K * 2 ^ 80 ≤ ((t1Rem (mkCtx q) cn rn K).hi : ℝ) := by
  set lo : ℕ := cn - rn with hlod
  have hlo : 0 < lo := by omega
  set c : ℝ := (lo : ℝ) / 8192 with hcd
  set ρ : ℝ := (rn : ℝ) / 8192 with hρd
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hc0 : 0 < c := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hx0 : 0 < x := hc0.trans_le hx
  have hcm : (RB.ofFrac (lo : ℤ) 8192).Mem c := mem_frac8192 lo
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have hcinv : (RB.ofFrac 8192 lo).Mem c⁻¹ := by
    have := RB.mem_ofFrac 8192 hlo
    rw [hcd, inv_div]; simpa using this
  have hratio : (RB.ofFrac (rn : ℤ) lo).Mem (ρ / c) := by
    have := mem_ofFrac_nat rn lo hlo
    have e : ρ / c = (rn : ℝ) / lo := by rw [hρd, hcd]; field_simp
    rw [e]; exact this
  have hr := mem_rate ok
  have hr0 := rate_pos
  have hE0 := mem_rbexp (RB.mem_neg (RB.mem_mul hr hcm))
  have hEg := RB.mem_mul hr hρm
  have hcx : c ≤ x := hx
  clear hx hcd hρd
  clear_value c ρ
  -- the computed majorant
  set M : ℝ := ∑ j ∈ Finset.range (K + 1),
    (Real.exp (-(rate * c)) * (rate * ρ) ^ j / (j.factorial : ℝ)) *
      (∑ i ∈ Finset.range 6, |coefR (i + 1)| * c⁻¹ ^ (i + 1) * (ρ / c) ^ (K - j) *
        ((i + 1 + (K - j) - 1).choose (K - j) : ℝ)) with hM
  have hmem : (t1Rem (mkCtx q) cn rn K).Mem M := by
    unfold t1Rem
    dsimp only
    rw [← hlod]
    refine mem_sumRB fun j hj => ?_
    have hj' : j ≤ K := Nat.lt_succ_iff.mp hj
    refine RB.mem_mul (mem_expSeq hE0 hEg (by omega)) ?_
    have hl : K - j < 24 := by omega
    rw [aget_memo _ hl]
    refine mem_sumRB fun i hi => ?_
    rw [aget_memo _ hi]
    exact mem_negPowSeq (RB.mem_mul (mem_absB (mem_coefL ok i hi)) (mem_powR hcinv (i + 1)))
      hratio (Nat.succ_pos i) (by omega)
  have hle : |T1J K x| * ρ ^ K ≤ M := by
    unfold T1J
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (pow_nonneg hρ0 K)).trans ?_
    rw [Finset.sum_mul, hM]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : ρ ^ K = ρ ^ j * ρ ^ (K - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
    rw [abs_mul, e, show |EJ j x| * |LJ_ (K - j) x| * (ρ ^ j * ρ ^ (K - j)) =
      (|EJ j x| * ρ ^ j) * (|LJ_ (K - j) x| * ρ ^ (K - j)) by ring]
    have hE : |EJ j x| * ρ ^ j ≤ Real.exp (-(rate * c)) * (rate * ρ) ^ j / (j.factorial : ℝ) := by
      unfold EJ
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hr0, Nat.abs_cast,
        abs_of_pos (Real.exp_pos _), mul_pow]
      have h1 : Real.exp (-rate * x) ≤ Real.exp (-(rate * c)) := by
        rw [neg_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hcx hr0.le))
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ rate ^ j / (j.factorial : ℝ) * ρ ^ j by positivity)
      refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
    have hL : |LJ_ (K - j) x| * ρ ^ (K - j) ≤
        ∑ i ∈ Finset.range 6, |coefR (i + 1)| * c⁻¹ ^ (i + 1) * (ρ / c) ^ (K - j) *
          ((i + 1 + (K - j) - 1).choose (K - j) : ℝ) := by
      unfold LJ_ LqJ
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (pow_nonneg hρ0 _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast, abs_of_pos (inv_pos.mpr (pow_pos hx0 _))]
      have h1 : (x ^ (i + 1 + (K - j)))⁻¹ ≤ (c ^ (i + 1 + (K - j)))⁻¹ :=
        inv_anti₀ (pow_pos hc0 _) (pow_le_pow_left₀ hc0.le hcx _)
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ |coefR (i + 1)| * ((i + 1 + (K - j) - 1).choose (K - j) : ℝ) *
          ρ ^ (K - j) by positivity)
      refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
      rw [div_pow, inv_pow, show (c ^ (i + 1 + (K - j)))⁻¹ =
        (c ^ (i + 1))⁻¹ * (c ^ (K - j))⁻¹ by rw [pow_add, mul_inv]]
      ring
    exact mul_le_mul hE hL (mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 _)) (by positivity)
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (RB.le_hi hmem)

end t1jet

/-! ### `e^{πθy} V̂_L(y)` -/

noncomputable def cv6R : ℝ := LJ.Pot.A * (kappa * kappa * kappa * kappa * kappa) / 120
noncomputable def cv3R : ℝ := -(LJ.Pot.B * (kappa * kappa))

noncomputable def pth : ℝ := π * h

noncomputable def VJ (l : ℕ) (y : ℝ) : ℝ :=
  kappa * (cv6R * (kappa ^ l * EiJet 6 l (kappa * y)) +
    cv3R * (kappa ^ l * EiJet 3 l (kappa * y)))

noncomputable def EPJ (j : ℕ) (y : ℝ) : ℝ := pth ^ j / (j.factorial : ℝ) * Real.exp (pth * y)

noncomputable def G2J (k : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), EPJ j y * VJ (k - j) y

lemma kappa_pos' : 0 < kappa := LJ.kappa_pos

lemma isJet_EiScaled (p : ℤ) : IsJet (fun l y => kappa ^ l * EiJet p l (kappa * y)) := by
  intro l y hy
  have hk := kappa_pos'
  have hin : HasDerivAt (fun y => kappa * y) kappa y := by
    simpa using (hasDerivAt_id y).const_mul kappa
  have h := (isJet_Ei p l (kappa * y) (mul_pos hk hy)).comp y hin
  refine (h.const_mul (kappa ^ l)).congr_deriv ?_
  dsimp only
  rw [pow_succ]; ring

lemma isJet_VJ : IsJet VJ := by
  exact (((isJet_EiScaled 6).const_mul cv6R).add ((isJet_EiScaled 3).const_mul cv3R)).const_mul
    kappa

lemma isJet_EPJ : IsJet EPJ := by
  intro j y _
  have hd : HasDerivAt (fun y => Real.exp (pth * y)) (Real.exp (pth * y) * pth) y := by
    have := ((hasDerivAt_id y).const_mul pth).exp
    simpa using this
  refine (hd.const_mul (pth ^ j / (j.factorial : ℝ))).congr_deriv ?_
  unfold EPJ
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma isJet_G2J : IsJet G2J := isJet_EPJ.mul isJet_VJ

/-- `V̂_L(y) = κ (cv₆ E₆(κy) + cv₃ E₃(κy))`. -/
lemma VLhat_eq {y : ℝ} (hy : 0 < y) :
    VLhat y = kappa * (cv6R * Ei 6 (kappa * y) + cv3R * Ei 3 (kappa * y)) := by
  have hk := kappa_pos'
  have t : tau0 = kappa := rfl
  have hz : 0 < kappa * y := mul_pos hk hy
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun τ => kappa * (LJ.Pot.A * τ ^ 4 / 120 - LJ.Pot.B * τ) *
      Real.exp (-(kappa ^ 2 * y) / τ)) kappa
  rw [mul_zero, mul_one] at hsub
  unfold VLhat
  rw [t, ← hsub, smul_eq_mul]
  have i6 := Ei_integrable 4 hz
  have i3 := Ei_integrable 1 hz
  have e : (∫ x in (0 : ℝ)..1, kappa * (LJ.Pot.A * (kappa * x) ^ 4 / 120 -
        LJ.Pot.B * (kappa * x)) * Real.exp (-(kappa ^ 2 * y) / (kappa * x))) =
      (kappa * LJ.Pot.A * kappa ^ 4 / 120) *
        (∫ x in (0 : ℝ)..1, x ^ (4 : ℤ) * Real.exp (-(kappa * y) / x)) -
      (kappa * LJ.Pot.B * kappa) *
        (∫ x in (0 : ℝ)..1, x ^ (1 : ℤ) * Real.exp (-(kappa * y) / x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (i6.const_mul _) (i3.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have e2 : -(kappa ^ 2 * y) / (kappa * x) = -(kappa * y) / x := by
      rcases eq_or_ne x 0 with hx | hx
      · simp [hx]
      · field_simp
    simp only [e2, zpow_ofNat, pow_one, zpow_one]
    ring
  rw [e]
  unfold Ei cv6R cv3R
  rw [show (6 : ℤ) - 2 = 4 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num]
  ring

lemma VJ_zero {y : ℝ} (hy : 0 < y) : VJ 0 y = VLhat y := by
  rw [VLhat_eq hy]
  unfold VJ EiJet
  simp

lemma G2J_zero {y : ℝ} (hy : 0 < y) : G2J 0 y = -T2 y := by
  unfold G2J T2
  rw [Finset.sum_range_one, Nat.sub_zero, VJ_zero hy, neg_neg]
  unfold EPJ pth
  simp

lemma hasDerivAt_T2 {y : ℝ} (hy : 0 < y) : HasDerivAt T2 (T2' y) y := by
  have h2 := ((LJ.hasDerivAt_exp_lin (π * h) y).mul (LJ.hasDerivAt_VLhat hy)).neg
  exact h2

lemma G2J_one {y : ℝ} (hy : 0 < y) : G2J 1 y = -T2' y := by
  have h1 := isJet_G2J 0 y hy
  simp only [Nat.cast_zero, zero_add, one_mul] at h1
  have h2 := (hasDerivAt_T2 hy).neg.congr_of_eventuallyEq (f₁ := G2J 0) (by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
    exact G2J_zero hx)
  exact h1.unique h2

/-! ### The computed jet -/

lemma mem_gUp {z g1 : RB} {x : ℝ} (hz : z.Mem x) (hx : 0 < x) (hg : g1.Mem (Gs 1 x)) (p : ℕ)
    (hp : 1 ≤ p) : (gUp z g1 p).Mem (Gs p x) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  unfold gUp
  rw [Nat.add_sub_cancel]
  induction n with
  | zero => simpa [iterFn] using hg
  | succ n ih =>
    rw [iterFn]
    have h := RB.mem_divNat (k := n + 1) (Nat.succ_pos n)
      (RB.mem_sub (RB.mem_ofInt 1) (RB.mem_mul hz (ih (by omega))))
    have hrec := Gs_rec ((n + 1 : ℕ) : ℤ) hx
    have e : Gs ((n + 1 + 1 : ℕ) : ℤ) x =
        (((1 : ℤ) : ℝ) - x * Gs ((n + 1 : ℕ) : ℤ) x) / ((n + 1 : ℕ) : ℝ) := by
      have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff h2]
      have e2 : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e2] at hrec
      rw [Int.cast_natCast] at hrec
      rw [Int.cast_one]
      linear_combination hrec
    rw [e]; exact h

lemma mem_uSeq {z g1 ratio : RB} {rl : Array RB} {x w : ℝ} (hz : z.Mem x) (hx : 0 < x)
    (hg : g1.Mem (Gs 1 x)) (hratio : ratio.Mem (w / x))
    (hrl : ∀ l ≤ 23, (aget rl l).Mem (w ^ l / (l.factorial : ℝ))) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ≤ 23) :
    (aget (uSeq z g1 ratio rl p) l).Mem (w ^ l / (l.factorial : ℝ) * Gs ((p : ℤ) - l) x) := by
  unfold uSeq
  rw [aget_iterArr _ _ hl]
  induction l with
  | zero => simpa [iterFn] using mem_gUp hz hx hg p hp
  | succ l ih =>
    rw [iterFn]
    have ih' := ih (by omega)
    split
    · rename_i hlp
      have h := RB.mem_mul (hrl (l + 1) hl) (mem_gUp hz hx hg (p - (l + 1)) (by omega))
      have e : ((p - (l + 1) : ℕ) : ℤ) = (p : ℤ) - ((l + 1 : ℕ) : ℤ) := by omega
      rwa [e] at h
    · rename_i hlp
      have hm : (((l + 1 - p : ℕ) : ℤ) : ℝ) = (l : ℝ) + 1 - p := by
        rw [Int.cast_natCast, Nat.cast_sub (by omega)]; push_cast; ring
      have h := RB.mem_divNat (k := l + 1) (Nat.succ_pos l) (RB.mem_mul hratio
        (RB.mem_add (hrl l (by omega)) (RB.mem_mulInt ((l + 1 - p : ℕ) : ℤ) ih')))
      have hrec := Gs_rec ((p : ℤ) - ((l + 1 : ℕ) : ℤ)) hx
      have e1 : (p : ℤ) - ((l + 1 : ℕ) : ℤ) + 1 = (p : ℤ) - l := by push_cast; ring
      rw [e1] at hrec
      have hG : Gs ((p : ℤ) - ((l + 1 : ℕ) : ℤ)) x =
          (1 + ((l : ℝ) + 1 - p) * Gs ((p : ℤ) - l) x) / x := by
        rw [eq_div_iff hx.ne']
        push_cast at hrec ⊢
        linear_combination hrec
      have e : w ^ (l + 1) / ((l + 1).factorial : ℝ) * Gs ((p : ℤ) - ((l + 1 : ℕ) : ℤ)) x =
          w / x * (w ^ l / (l.factorial : ℝ) + (((l + 1 - p : ℕ) : ℤ) : ℝ) *
            (w ^ l / (l.factorial : ℝ) * Gs ((p : ℤ) - l) x)) / ((l + 1 : ℕ) : ℝ) := by
        have h1 : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
        have h2 : ((l : ℝ) + 1) ≠ 0 := by positivity
        rw [hm, hG, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        push_cast
        field_simp
      rw [e]; exact h

section g2

variable {q : Quad} (ok : CtxOk q)

include ok in
lemma mem_cv6 : (cv6 (mkCtx q)).Mem cv6R := by
  have k : (mkCtx q).kappa.Mem kappa := mem_kappa
  exact RB.mem_divNat (k := 120) (by norm_num) (RB.mem_mul (mem_a12 ok)
    (RB.mem_mul (RB.mem_mul (RB.mem_mul (RB.mem_mul k k) k) k) k))

include ok in
lemma mem_cv3 : (cv3 (mkCtx q)).Mem cv3R := by
  have k : (mkCtx q).kappa.Mem kappa := mem_kappa
  exact RB.mem_neg (RB.mem_mul (mem_a6 ok) (RB.mem_mul k k))

lemma mem_pthR : pthR.Mem pth := RB.mem_mul mem_piR mem_thetaR

lemma VJ_mul_pow (l : ℕ) {y : ℝ} (ρ : ℝ) :
    VJ l y * ρ ^ l = Real.exp (-(kappa * y)) * ((-1) ^ l * (kappa *
      (cv6R * ((kappa * ρ) ^ l / (l.factorial : ℝ) * Gs ((6 : ℕ) - (l : ℤ)) (kappa * y)) +
       cv3R * ((kappa * ρ) ^ l / (l.factorial : ℝ) * Gs ((3 : ℕ) - (l : ℤ)) (kappa * y))))) := by
  unfold VJ EiJet
  rw [Ei_eq_Gs, Ei_eq_Gs, mul_pow]
  push_cast
  ring

include ok in
lemma mem_g2Jet {cn rn K k : ℕ} {G : Array RB} (hcn : 0 < cn) (hk : k < K) (hK : K ≤ 24)
    (hG : g2Jet (mkCtx q) cn rn K = some G) :
    (aget G k).Mem (G2J k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  set c : ℝ := (cn : ℝ) / 8192 with hcd
  set ρ : ℝ := (rn : ℝ) / 8192 with hρd
  have hcn' : (0 : ℝ) < cn := by exact_mod_cast hcn
  have hc0 : 0 < c := by positivity
  have hcm : (RB.ofFrac (cn : ℤ) 8192).Mem c := mem_frac8192 cn
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have hkm : (mkCtx q).kappa.Mem kappa := mem_kappa
  have hz := RB.mem_mul hkm hcm
  have hzpos : 0 < kappa * c := mul_pos kappa_pos' hc0
  have hratio : (RB.ofFrac (rn : ℤ) cn).Mem (kappa * ρ / (kappa * c)) := by
    have := mem_ofFrac_nat rn cn hcn
    have e : kappa * ρ / (kappa * c) = (rn : ℝ) / cn := by
      rw [mul_div_mul_left _ _ kappa_pos'.ne', hρd, hcd]; field_simp
    rw [e]; exact this
  unfold g2Jet at hG
  rw [Option.map_eq_some_iff] at hG
  obtain ⟨g1, hg1, hG⟩ := hG
  have hg := mem_g1At hz hg1
  unfold g2Body at hG
  dsimp only at hG
  rw [← hG, aget_memo _ hk]
  have hrl : ∀ l ≤ 23, (aget (expSeq (RB.ofInt 1) ((mkCtx q).kappa * RB.ofFrac (rn : ℤ) 8192)) l).Mem
      ((kappa * ρ) ^ l / (l.factorial : ℝ)) := by
    intro l hl
    have h := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul hkm hρm) hl
    rwa [Int.cast_one, one_mul] at h
  have e : G2J k c * ρ ^ k = Real.exp (pth * c - kappa * c) *
      ∑ j ∈ Finset.range (k + 1), (pth ^ j / (j.factorial : ℝ) * ρ ^ j) *
        ((-1) ^ (k - j) * (kappa *
          (cv6R * ((kappa * ρ) ^ (k - j) / ((k - j).factorial : ℝ) *
              Gs ((6 : ℕ) - ((k - j : ℕ) : ℤ)) (kappa * c)) +
           cv3R * ((kappa * ρ) ^ (k - j) / ((k - j).factorial : ℝ) *
              Gs ((3 : ℕ) - ((k - j : ℕ) : ℤ)) (kappa * c))))) := by
    unfold G2J
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ρ ^ k = ρ ^ j * ρ ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
    have h2 := VJ_mul_pow (k - j) (y := c) ρ
    have h3 : Real.exp (pth * c - kappa * c) = Real.exp (pth * c) * Real.exp (-(kappa * c)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [h3, h1]
    unfold EPJ
    linear_combination (pth ^ j / (j.factorial : ℝ) * Real.exp (pth * c) * ρ ^ j) * h2
  rw [e]
  refine RB.mem_mul (mem_rbexp (RB.mem_sub (RB.mem_mul mem_pthR hcm) hz)) (mem_sumRB fun j hj => ?_)
  have hj' : j ≤ k := Nat.lt_succ_iff.mp hj
  refine RB.mem_mul ?_ ?_
  · have h := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_pthR hρm) (j := j) (by omega)
    have e2 : ((1 : ℤ) : ℝ) * (pth * ρ) ^ j / (j.factorial : ℝ) =
        pth ^ j / (j.factorial : ℝ) * ρ ^ j := by
      rw [Int.cast_one, one_mul, mul_pow]; ring
    rwa [e2] at h
  · have hl : k - j < 24 := by omega
    rw [aget_memo _ hl]
    have h6 := mem_uSeq hz hzpos hg hratio hrl (p := 6) (l := k - j) (by norm_num) (by omega)
    have h3 := mem_uSeq hz hzpos hg hratio hrl (p := 3) (l := k - j) (by norm_num) (by omega)
    have hv := RB.mem_mul hkm (RB.mem_add (RB.mem_mul (mem_cv6 ok) h6)
      (RB.mem_mul (mem_cv3 ok) h3))
    split
    · rename_i heven
      have : ((-1 : ℝ)) ^ (k - j) = 1 := (Nat.even_iff.mpr heven).neg_one_pow
      rw [this, one_mul]; exact hv
    · rename_i hodd
      have : ((-1 : ℝ)) ^ (k - j) = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
      rw [this, neg_one_mul]; exact RB.mem_neg hv

/-- Majorant of `VJ l y ρ^l` for `y ≥ y₀`. -/
lemma abs_VJ_le (l : ℕ) {y y0 ρ : ℝ} (hy0 : 0 < y0) (hy : y0 ≤ y) (hρ : 0 ≤ ρ) :
    |VJ l y| * ρ ^ l ≤ Real.exp (-(kappa * y0)) * (kappa *
      (|cv6R| * ((kappa * ρ) ^ l / (l.factorial : ℝ) * Gs ((6 : ℕ) - (l : ℤ)) (kappa * y0)) +
       |cv3R| * ((kappa * ρ) ^ l / (l.factorial : ℝ) * Gs ((3 : ℕ) - (l : ℤ)) (kappa * y0)))) := by
  have hk := kappa_pos'
  have hky : 0 < kappa * y0 := mul_pos hk hy0
  have hle : kappa * y0 ≤ kappa * y := mul_le_mul_of_nonneg_left hy hk.le
  have hE : ∀ p : ℤ, |EiJet p l (kappa * y)| ≤ Ei (p - l) (kappa * y0) / (l.factorial : ℝ) := by
    intro p
    unfold EiJet
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast,
      abs_of_nonneg (Ei_nonneg _ _), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Ei_antitone _ hky hle) (Nat.cast_nonneg _)
  have h6 := hE 6
  have h3 := hE 3
  have key : |VJ l y| ≤ kappa * (|cv6R| * (kappa ^ l * (Ei (6 - l) (kappa * y0) / (l.factorial : ℝ)))
      + |cv3R| * (kappa ^ l * (Ei (3 - l) (kappa * y0) / (l.factorial : ℝ)))) := by
    unfold VJ
    rw [abs_mul, abs_of_pos hk]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hk.le
    · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hk.le l)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (pow_nonneg hk.le l))
        (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hk.le l)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg hk.le l))
        (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_right key (pow_nonneg hρ l)).trans (le_of_eq ?_)
  rw [Ei_eq_Gs, Ei_eq_Gs, mul_pow]
  push_cast
  ring

include ok in
lemma g2Rem_bound {cn rn K : ℕ} {B : RB} (hrc : rn < cn) (hK : K ≤ 23)
    (hB : g2Rem (mkCtx q) cn rn K = some B) {y : ℝ} (hy : ((cn - rn : ℕ) : ℝ) / 8192 ≤ y)
    (hy2 : y ≤ ((cn + rn : ℕ) : ℝ) / 8192) :
    |G2J K y| * ((rn : ℝ) / 8192) ^ K * 2 ^ 80 ≤ (B.hi : ℝ) := by
  set lo : ℕ := cn - rn with hlod
  have hlo : 0 < lo := by omega
  set c : ℝ := (lo : ℝ) / 8192 with hcd
  set d : ℝ := ((cn + rn : ℕ) : ℝ) / 8192 with hdd
  set ρ : ℝ := (rn : ℝ) / 8192 with hρd
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hc0 : 0 < c := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hcm : (RB.ofFrac (lo : ℤ) 8192).Mem c := mem_frac8192 lo
  have hdm : (RB.ofFrac ((cn + rn : ℕ) : ℤ) 8192).Mem d := mem_frac8192 (cn + rn)
  have hρm : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have hkm : (mkCtx q).kappa.Mem kappa := mem_kappa
  have hz := RB.mem_mul hkm hcm
  have hzpos : 0 < kappa * c := mul_pos kappa_pos' hc0
  have hratio : (RB.ofFrac (rn : ℤ) lo).Mem (kappa * ρ / (kappa * c)) := by
    have := mem_ofFrac_nat rn lo hlo
    have e : kappa * ρ / (kappa * c) = (rn : ℝ) / lo := by
      rw [mul_div_mul_left _ _ kappa_pos'.ne', hρd, hcd]; field_simp
    rw [e]; exact this
  unfold g2Rem at hB
  rw [← hlod, Option.map_eq_some_iff] at hB
  obtain ⟨g1, hg1, hB⟩ := hB
  have hg := mem_g1At hz hg1
  unfold g2RemBody at hB
  dsimp only at hB
  rw [← hlod] at hB
  have hrl : ∀ l ≤ 23, (aget (expSeq (RB.ofInt 1) ((mkCtx q).kappa * RB.ofFrac (rn : ℤ) 8192)) l).Mem
      ((kappa * ρ) ^ l / (l.factorial : ℝ)) := by
    intro l hl
    have h := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul hkm hρm) hl
    rwa [Int.cast_one, one_mul] at h
  set W : ℕ → ℝ := fun l => kappa *
    (|cv6R| * ((kappa * ρ) ^ l / (l.factorial : ℝ) * Gs ((6 : ℕ) - (l : ℤ)) (kappa * c)) +
     |cv3R| * ((kappa * ρ) ^ l / (l.factorial : ℝ) * Gs ((3 : ℕ) - (l : ℤ)) (kappa * c)))
    with hW
  set M : ℝ := Real.exp (pth * d - kappa * c) *
    ∑ j ∈ Finset.range (K + 1), (pth ^ j / (j.factorial : ℝ) * ρ ^ j) * W (K - j) with hM
  have hmem : B.Mem M := by
    rw [← hB, hM]
    refine RB.mem_mul (mem_rbexp (RB.mem_sub (RB.mem_mul mem_pthR hdm) hz))
      (mem_sumRB fun j hj => ?_)
    have hj' : j ≤ K := Nat.lt_succ_iff.mp hj
    refine RB.mem_mul ?_ ?_
    · have h := mem_expSeq (RB.mem_ofInt 1) (RB.mem_mul mem_pthR hρm) (j := j) (by omega)
      have e2 : ((1 : ℤ) : ℝ) * (pth * ρ) ^ j / (j.factorial : ℝ) =
          pth ^ j / (j.factorial : ℝ) * ρ ^ j := by
        rw [Int.cast_one, one_mul, mul_pow]; ring
      rwa [e2] at h
    · have hl : K - j < 24 := by omega
      rw [aget_memo _ hl, hW]
      have h6 := mem_uSeq hz hzpos hg hratio hrl (p := 6) (l := K - j) (by norm_num) (by omega)
      have h3 := mem_uSeq hz hzpos hg hratio hrl (p := 3) (l := K - j) (by norm_num) (by omega)
      exact RB.mem_mul hkm (RB.mem_add (RB.mem_mul (mem_absB (mem_cv6 ok)) h6)
        (RB.mem_mul (mem_absB (mem_cv3 ok)) h3))
  have hW0 : ∀ l, 0 ≤ W l := by
    intro l
    have hk := kappa_pos'.le
    rw [hW]
    refine mul_nonneg hk (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg ?_ (Gs_nonneg _ _)))
      (mul_nonneg (abs_nonneg _) (mul_nonneg ?_ (Gs_nonneg _ _)))) <;> positivity
  have hle : |G2J K y| * ρ ^ K ≤ M := by
    unfold G2J
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (pow_nonneg hρ0 K)).trans ?_
    rw [Finset.sum_mul, hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : ρ ^ K = ρ ^ j * ρ ^ (K - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
    rw [abs_mul, e, show |EPJ j y| * |VJ (K - j) y| * (ρ ^ j * ρ ^ (K - j)) =
      (|EPJ j y| * ρ ^ j) * (|VJ (K - j) y| * ρ ^ (K - j)) by ring]
    have hp0 : 0 ≤ pth := mul_nonneg Real.pi_pos.le h_pos.le
    have hE : |EPJ j y| * ρ ^ j ≤
        Real.exp (pth * d) * (pth ^ j / (j.factorial : ℝ) * ρ ^ j) := by
      unfold EPJ
      rw [abs_of_nonneg (by positivity)]
      have h1 : Real.exp (pth * y) ≤ Real.exp (pth * d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy2 hp0)
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ pth ^ j / (j.factorial : ℝ) * ρ ^ j by positivity)
      refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
    have hV := abs_VJ_le (K - j) hc0 hy hρ0
    have h4 := mul_le_mul hE hV (mul_nonneg (abs_nonneg _) (pow_nonneg hρ0 _)) (by positivity)
    refine h4.trans (le_of_eq ?_)
    have h3 : Real.exp (pth * d - kappa * c) = Real.exp (pth * d) * Real.exp (-(kappa * c)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [h3, hW]; ring
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (RB.le_hi hmem)

end g2

end LJCheck
