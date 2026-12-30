import LJ.Num.FixSound
import LJCheck.Model
import LJ.Lattice
import Mathlib.Algebra.Order.Antidiag.Prod

/-! Enclosures of the lattice sums `Z(6)`, `Z(12)` and of `a⁻⁶`, `a⁻¹²`. -/

open scoped Real

namespace LJCheck

open LJ (NZ aLJ)
open OAI.SharpPlanar (hexNat)

/-- The six rotations of the triangular lattice. -/
def rot : Fin 6 → ℤ × ℤ → ℤ × ℤ
  | 0, p => (p.1, p.2)
  | 1, p => (-p.2, p.1 + p.2)
  | 2, p => (-(p.1 + p.2), p.1)
  | 3, p => (-p.1, -p.2)
  | 4, p => (p.2, -(p.1 + p.2))
  | 5, p => (p.1 + p.2, -p.1)

noncomputable def qf (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2

lemma qf_rot (k : Fin 6) (p : ℤ × ℤ) : qf (rot k p) = qf p := by
  fin_cases k <;> simp [rot, qf] <;> ring

/-- The sector `m ≥ 1`, `n ≥ 0`, rotated. -/
def sec (x : Fin 6 × ℕ × ℕ) : ℤ × ℤ := rot x.1 ((x.2.1 : ℤ) + 1, (x.2.2 : ℤ))

lemma sec_ne_zero (x : Fin 6 × ℕ × ℕ) : sec x ≠ 0 := by
  obtain ⟨k, m, n⟩ := x
  intro h
  rw [Prod.ext_iff] at h
  fin_cases k <;> simp [sec, rot] at h <;> omega

lemma sec_injective : Function.Injective sec := by
  rintro ⟨k, m, n⟩ ⟨k', m', n'⟩ h
  rw [Prod.ext_iff] at h
  fin_cases k <;> fin_cases k' <;> simp [sec, rot] at h <;>
    first
      | (exfalso; omega)
      | (refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp <;> omega)

lemma sec_surj (p : ℤ × ℤ) (hp : p ≠ 0) : ∃ x, sec x = p := by
  obtain ⟨a, b⟩ := p
  have h0 : ¬(a = 0 ∧ b = 0) := fun h => hp (by rw [h.1, h.2]; rfl)
  have mk : ∀ (k : Fin 6) (m n : ℤ), 1 ≤ m → 0 ≤ n → rot k (m, n) = (a, b) →
      ∃ x, sec x = (a, b) := by
    intro k m n hm hn h
    refine ⟨(k, (m - 1).toNat, n.toNat), ?_⟩
    have e1 : (((m - 1).toNat : ℕ) : ℤ) + 1 = m := by omega
    have e2 : ((n.toNat : ℕ) : ℤ) = n := by omega
    simp only [sec]
    rw [e1, e2]
    exact h
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases le_or_gt b 0 with hb | hb
    · exact mk 3 (-a) (-b) (by omega) (by omega) (by simp [rot])
    · rcases le_or_gt (a + b) 0 with hab | hab
      · exact mk 2 b (-(a + b)) (by omega) (by omega) (by simp [rot])
      · exact mk 1 (a + b) (-a) (by omega) (by omega) (by simp [rot])
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact mk 4 (-b) a (by omega) (by omega) (by simp [rot, ha])
    · exact absurd ⟨ha, hb⟩ h0
    · exact mk 1 b 0 (by omega) le_rfl (by simp [rot, ha])
  · rcases le_or_gt 0 b with hb | hb
    · exact mk 0 a b (by omega) hb (by simp [rot])
    · rcases le_or_gt 0 (a + b) with hab | hab
      · exact mk 5 (-b) (a + b) (by omega) hab (by simp [rot])
      · exact mk 4 (-(a + b)) a (by omega) (by omega) (by simp [rot])

noncomputable def secEquiv : Fin 6 × ℕ × ℕ ≃ NZ :=
  Equiv.ofBijective (fun x => ⟨sec x, sec_ne_zero x⟩)
    ⟨fun _ _ h => sec_injective (congrArg Subtype.val h),
     fun p => by
      obtain ⟨x, hx⟩ := sec_surj p.1 p.2
      exact ⟨x, Subtype.ext hx⟩⟩

/-- Term of the sector sum. -/
noncomputable def term (k : ℕ) (mn : ℕ × ℕ) : ℝ := (qf ((mn.1 : ℤ) + 1, (mn.2 : ℤ)) ^ k)⁻¹

noncomputable def inner (k s : ℕ) : ℝ := ∑ m ∈ Finset.range (s + 1), term k (m, s - m)

lemma term_nonneg (k : ℕ) (mn : ℕ × ℕ) : 0 ≤ term k mn := by
  unfold term qf
  have : (0 : ℝ) ≤ ((mn.1 : ℤ) + 1 : ℤ) := by positivity
  positivity

lemma zeta_eq_sector {k : ℕ} (hk : 2 ≤ k) :
    Summable (term k) ∧
    (∑' p : NZ, ((hexNat p.1 : ℝ) ^ k)⁻¹) = 6 * ∑' mn, term k mn := by
  have hs := LJ.summable_hex_inv_pow hk
  have hcomp : ∀ x : Fin 6 × ℕ × ℕ,
      ((hexNat (secEquiv x).1 : ℝ) ^ k)⁻¹ = term k x.2 := by
    intro x
    have e : (hexNat (secEquiv x).1 : ℝ) = qf (sec x) := LJ.hexNat_cast _
    rw [e]
    unfold term sec
    rw [qf_rot]
  have hs' : Summable (fun x : Fin 6 × ℕ × ℕ => term k x.2) :=
    (secEquiv.summable_iff.mpr hs).congr hcomp
  have ht : Summable (term k) := by
    have h := hs'.comp_injective (i := fun mn : ℕ × ℕ => ((0 : Fin 6), mn))
      (fun _ _ h => (Prod.ext_iff.mp h).2)
    exact h
  refine ⟨ht, ?_⟩
  rw [← secEquiv.tsum_eq (fun p : NZ => ((hexNat p.1 : ℝ) ^ k)⁻¹), tsum_congr hcomp,
    hs'.tsum_prod, tsum_fintype]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma tsum_term_eq {k : ℕ} (ht : Summable (term k)) :
    Summable (inner k) ∧ ∑' mn, term k mn = ∑' s, inner k s := by
  have h1 : Summable (fun x : (Σ s : ℕ, Finset.HasAntidiagonal.antidiagonal s) =>
      term k (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr ht
  have hin : ∀ s, (∑' x : Finset.HasAntidiagonal.antidiagonal s,
      term k (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨s, x⟩)) = inner k s := by
    intro s
    rw [tsum_fintype]
    have e : ∀ x : Finset.HasAntidiagonal.antidiagonal s,
        term k (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨s, x⟩) = term k x.1 := fun x => rfl
    simp_rw [e]
    rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal s) (term k),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  have h2 := h1.sigma
  refine ⟨h2.congr hin, ?_⟩
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (term k), h1.tsum_sigma]
  exact tsum_congr hin

lemma inner_le {k : ℕ} (s : ℕ) :
    inner k s ≤ (4 / 3) ^ k * ((((s : ℝ) + 1) ^ (2 * k - 1)))⁻¹ ∨ k = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Or.inr hk
  refine Or.inl ?_
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hb : ∀ m ∈ Finset.range (s + 1),
      term k (m, s - m) ≤ (4 / 3) ^ k * (((s : ℝ) + 1) ^ (2 * k))⁻¹ := by
    intro m hm
    have hm' : m ≤ s := by simpa [Nat.lt_succ_iff] using hm
    have e : qf ((m : ℤ) + 1, ((s - m : ℕ) : ℤ)) =
        ((s : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) * ((s : ℝ) - m) := by
      unfold qf
      push_cast [hm']
      ring
    have hge : 3 / 4 * ((s : ℝ) + 1) ^ 2 ≤ qf ((m : ℤ) + 1, ((s - m : ℕ) : ℤ)) := by
      rw [e]
      nlinarith [sq_nonneg (((m : ℝ) + 1) - ((s : ℝ) - m))]
    have hpos : (0 : ℝ) < 3 / 4 * ((s : ℝ) + 1) ^ 2 := by positivity
    have h := inv_anti₀ (pow_pos hpos k) (pow_le_pow_left₀ hpos.le hge k)
    unfold term
    refine h.trans (le_of_eq ?_)
    rw [mul_pow, mul_inv, ← pow_mul, ← inv_pow]
    congr 2
    norm_num
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e2 : (2 * k) = (2 * k - 1) + 1 := by omega
  rw [e2, pow_succ]
  push_cast
  field_simp

lemma pow_tele (p j : ℕ) (hj : 1 ≤ j) :
    (p : ℝ) / ((j : ℝ) + 1) ^ (p + 1) ≤ 1 / (j : ℝ) ^ p - 1 / ((j : ℝ) + 1) ^ p := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / j by
    have : (0 : ℝ) ≤ 1 / j := by positivity
    linarith) p
  have h1 : 1 + (p : ℝ) / ((j : ℝ) + 1) ≤ (((j : ℝ) + 1) / j) ^ p := by
    have e : ((j : ℝ) + 1) / j = 1 + 1 / j := by field_simp
    rw [e]
    refine le_trans ?_ hb
    have : (p : ℝ) / ((j : ℝ) + 1) ≤ p * (1 / j) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hj0 (by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) ^ p by positivity)
  have e1 : 1 / ((j : ℝ) + 1) ^ p * (((j : ℝ) + 1) / j) ^ p = 1 / (j : ℝ) ^ p := by
    rw [div_pow]; field_simp
  have e2 : 1 / ((j : ℝ) + 1) ^ p * (1 + (p : ℝ) / ((j : ℝ) + 1)) =
      1 / ((j : ℝ) + 1) ^ p + (p : ℝ) / ((j : ℝ) + 1) ^ (p + 1) := by
    rw [pow_succ]; field_simp
  rw [e1, e2] at h2
  linarith

lemma tail_bound {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) (hs : Summable (inner k)) :
    ∑' s, inner k (s + N) ≤ (4 / 3) ^ k / ((2 * k - 2 : ℕ) * (N : ℝ) ^ (2 * k - 2)) := by
  set p := 2 * k - 2 with hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs' : Summable (fun s => inner k (s + N)) := (summable_nat_add_iff N).mpr hs
  set f : ℕ → ℝ := fun s => (4 / 3) ^ k / p * (1 / ((s + N : ℕ) : ℝ) ^ p) with hf
  have hb : ∀ s, inner k (s + N) ≤ f s - f (s + 1) := by
    intro s
    rcases inner_le (k := k) (s + N) with h | h
    · refine h.trans ?_
      have ht := pow_tele p (s + N) (by omega)
      have e1 : 2 * k - 1 = p + 1 := by omega
      have e2 : ((s + 1 + N : ℕ) : ℝ) = ((s + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e1, hf]
      dsimp only
      rw [e2, ← mul_sub, div_mul_eq_mul_div, le_div_iff₀ hp0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_eq_div]
      exact ht
    · omega
  refine Real.tsum_le_of_sum_range_le (fun s => ?_) (fun n => ?_)
  · exact Finset.sum_nonneg fun m _ => term_nonneg _ _
  · refine (Finset.sum_le_sum fun s _ => hb s).trans ?_
    rw [Finset.sum_range_sub' f n]
    have h0 : f 0 = (4 / 3) ^ k / ((p : ℝ) * (N : ℝ) ^ p) := by
      rw [hf]; dsimp only; rw [zero_add]; field_simp
    have hn : 0 ≤ f n := by rw [hf]; positivity
    linarith

lemma sectorSum_err (k N : ℕ) :
    0 ≤ (∑ s ∈ Finset.range N, inner k s) * 2 ^ 80 - (sectorSum k N : ℝ) ∧
    (∑ s ∈ Finset.range N, inner k s) * 2 ^ 80 - (sectorSum k N : ℝ) ≤
      ((N * (N + 1) / 2 : ℕ) : ℝ) := by
  have hterm : ∀ s m, m ≤ s →
      0 ≤ term k (m, s - m) * 2 ^ 80 - (sectorTerm k (s + 1) (m + 1) : ℝ) ∧
      term k (m, s - m) * 2 ^ 80 - (sectorTerm k (s + 1) (m + 1) : ℝ) ≤ 1 := by
    intro s m hm
    set Q : ℕ := ((m + 1) * (m + 1) + (m + 1) * (s + 1 - (m + 1)) +
      (s + 1 - (m + 1)) * (s + 1 - (m + 1))) ^ k with hQ
    have hQ0 : 0 < Q := by rw [hQ]; exact pow_pos (by positivity) k
    have h := ediv_bounds unit (Q : ℤ) (by exact_mod_cast hQ0)
    have e : term k (m, s - m) * 2 ^ 80 = ((unit : ℤ) : ℝ) / (((Q : ℕ) : ℤ) : ℝ) := by
      have hsm : s + 1 - (m + 1) = s - m := by omega
      have e2 : qf ((m : ℤ) + 1, ((s - m : ℕ) : ℤ)) ^ k = (Q : ℝ) := by
        rw [hQ, hsm]; unfold qf; push_cast; ring
      unfold term
      rw [e2, unit_cast, Int.cast_natCast]
      ring
    rw [e]
    exact h
  have e : (∑ s ∈ Finset.range N, inner k s) * 2 ^ 80 - (sectorSum k N : ℝ) =
      ∑ s ∈ Finset.range N, ∑ m ∈ Finset.range (s + 1),
        (term k (m, s - m) * 2 ^ 80 - (sectorTerm k (s + 1) (m + 1) : ℝ)) := by
    unfold sectorSum inner
    rw [sumInt_eq, Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sumInt_eq, Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hcount : ∑ s ∈ Finset.range N, ((s + 1 : ℕ) : ℝ) = ((N * (N + 1) / 2 : ℕ) : ℝ) := by
    have h : ∑ s ∈ Finset.range N, (s + 1) = N * (N + 1) / 2 := by
      have h2 := Finset.sum_range_id_mul_two (N + 1)
      rw [Finset.sum_range_succ'] at h2
      simp only [add_zero, Nat.add_sub_cancel] at h2
      rw [mul_comm N]
      omega
    rw [← h, Nat.cast_sum]
  rw [e]
  refine ⟨Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun m hm =>
    (hterm s m (by simpa [Nat.lt_succ_iff] using hm)).1, ?_⟩
  rw [← hcount]
  refine Finset.sum_le_sum fun s _ => ?_
  refine (Finset.sum_le_sum fun m hm =>
    (hterm s m (by simpa [Nat.lt_succ_iff] using hm)).2).trans ?_
  simp

lemma mem_zetaR {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    (zetaR k N).Mem (∑' p : NZ, ((hexNat p.1 : ℝ) ^ k)⁻¹) := by
  obtain ⟨ht, heq⟩ := zeta_eq_sector hk
  obtain ⟨hin, heq2⟩ := tsum_term_eq ht
  have hsplit := hin.sum_add_tsum_nat_add N
  have hT0 : 0 ≤ ∑' s, inner k (s + N) :=
    tsum_nonneg fun s => Finset.sum_nonneg fun m _ => term_nonneg _ _
  have hT := tail_bound hk hN hin
  have hE := sectorSum_err k N
  have hTU : (∑' s, inner k (s + N)) * 2 ^ 80 ≤ (tailUnits k N : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hT (by positivity)).trans ?_
    unfold tailUnits
    set D : ℕ := 3 ^ k * (2 * k - 2) * N ^ (2 * k - 2) with hD
    have hD0 : 0 < D := by
      rw [hD]
      exact Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (pow_pos (by omega) _)
    have hu : unit.toNat = 2 ^ 80 := by decide
    have h := natDiv_bound (unit.toNat * 4 ^ k) D hD0
    have e : (4 / 3 : ℝ) ^ k / ((2 * k - 2 : ℕ) * (N : ℝ) ^ (2 * k - 2)) * 2 ^ 80 =
        ((unit.toNat * 4 ^ k : ℕ) : ℝ) / (D : ℝ) := by
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hp0 : ((2 * k - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k - 2 ≠ 0)
      have h1 : ((unit.toNat * 4 ^ k : ℕ) : ℝ) = 2 ^ 80 * 4 ^ k := by
        rw [hu]; push_cast; ring
      have h2 : (D : ℝ) = 3 ^ k * ((2 * k - 2 : ℕ) : ℝ) * (N : ℝ) ^ (2 * k - 2) := by
        rw [hD]; push_cast; ring
      rw [h1, h2, div_pow]
      field_simp
    rw [e]
    refine h.trans (le_of_eq ?_)
    push_cast; ring
  have htot : (∑' p : NZ, ((hexNat p.1 : ℝ) ^ k)⁻¹) * 2 ^ 80 - ((6 * sectorSum k N : ℤ) : ℝ) =
      6 * (((∑ s ∈ Finset.range N, inner k s) * 2 ^ 80 - (sectorSum k N : ℝ)) +
        (∑' s, inner k (s + N)) * 2 ^ 80) := by
    rw [heq, heq2, ← hsplit]; push_cast; ring
  unfold RB.Mem zetaR
  dsimp only
  rw [htot, abs_of_nonneg (by
    have := mul_nonneg hT0 (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
    linarith [hE.1])]
  have er : ((6 * (N * (N + 1) / 2 + tailUnits k N) : ℕ) : ℝ) =
      6 * (((N * (N + 1) / 2 : ℕ) : ℝ) + (tailUnits k N : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_add]; norm_num
  rw [er]
  linarith [hE.2]

/-- `a⁻⁶ = Z(6)/Z(12)`. -/
lemma mem_mkA6 (h : (zetaR 6 100).pos = true) : mkA6.Mem ((aLJ ^ 6)⁻¹) := by
  have h6 := mem_zetaR (k := 3) (N := 1000) (by norm_num) (by norm_num)
  have h12 := mem_zetaR (k := 6) (N := 100) (by norm_num) (by norm_num)
  have e : (aLJ ^ 6)⁻¹ = (∑' p : NZ, ((hexNat p.1 : ℝ) ^ 3)⁻¹) *
      (∑' p : NZ, ((hexNat p.1 : ℝ) ^ 6)⁻¹)⁻¹ := by
    rw [LJ.aLJ_pow_six, ← LJ.zetaA2_six, ← LJ.zetaA2_twelve, inv_div, div_eq_mul_inv]
  rw [e]
  exact RB.mem_mul h6 (RB.mem_inv h12 h)

end LJCheck
