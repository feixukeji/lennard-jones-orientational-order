import LJLocal.CanonPhi

/-!
# The surface energy of a convex piece of a compressed lattice

If `S ⊂ ℤ²` consists of the lattice points of a convex set (or of an initial segment of them) then,
for every lattice vector `v`, few points `p ∈ S` have `p + v ∉ S`.  Summing over `v` bounds the
excess of the piece `S` of the lattice of spacing `a t^{-1/6}`.
-/

open scoped Real

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat)

/-! ### `∑_{v ≠ 0} |v|^{-4} ≤ 100` -/

lemma sum_nat_inv (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 + (n : ℝ) ^ 2)⁻¹ ≤ 3 - 2 / ((M : ℝ) + 1) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h : (1 + ((M : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 2) := by
      have e : (2 : ℝ) / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 2) = 2 / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
        field_simp; ring
      rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (M : ℝ)]
    have e2 : (M : ℝ) + 1 + 1 = M + 2 := by ring
    push_cast
    rw [e2]
    linarith

lemma tsum_int_inv : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) ∧
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹ ≤ 5 := by
  have hs : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => inv_anti₀ (by positivity)
      (by linarith [sq_nonneg (n : ℝ)])) summable_int_inv_sq
  refine ⟨hs, ?_⟩
  have h1 := tsum_nat_add_neg hs
  simp only [Int.cast_neg, neg_sq, Int.cast_natCast, Int.cast_zero] at h1
  have h0 : (1 + (0 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
  rw [h0] at h1
  have h2 : ∑' n : ℕ, ((1 + (n : ℝ) ^ 2)⁻¹ + (1 + (n : ℝ) ^ 2)⁻¹) ≤ 6 := by
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun M => ?_
    rw [Finset.sum_add_distrib]
    have h3 := sum_nat_inv M
    have h4 : ∑ n ∈ Finset.range M, (1 + (n : ℝ) ^ 2)⁻¹ ≤
        ∑ n ∈ Finset.range (M + 1), (1 + (n : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        fun _ _ _ => by positivity
    have : 0 ≤ 2 / ((M : ℝ) + 1) := by positivity
    linarith
  linarith

lemma hex_sq_sum : ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 2)⁻¹ ≤ 100 := by
  obtain ⟨hs, h5⟩ := tsum_int_inv
  set f : ℤ → ℝ := fun n => (1 + (n : ℝ) ^ 2)⁻¹ with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hp : Summable fun x : ℤ × ℤ => f x.1 * f x.2 := hs.mul_of_nonneg hs hf0 hf0
  have h1 : ∑' p : ℤ × ℤ, f p.1 * f p.2 = (∑' n, f n) * ∑' n, f n := (hs.tsum_mul_tsum hs hp).symm
  have h0 : 0 ≤ ∑' n, f n := tsum_nonneg hf0
  have hle : ∀ p : NZ, ((hexNat p.1 : ℝ) ^ 2)⁻¹ ≤ 4 * (f p.1.1 * f p.1.2) := by
    intro p
    have g1 := one_le_hexNat p
    have g2 := hexNat_ge_half p.1
    have g3 := hexNat_cast p.1
    set h : ℝ := (hexNat p.1 : ℝ)
    set x : ℝ := (p.1.1 : ℝ)
    set y : ℝ := (p.1.2 : ℝ)
    have g4 : (x * y) ^ 2 ≤ h ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · nlinarith [sq_nonneg (x + y)]
      · nlinarith [sq_nonneg x, sq_nonneg y]
    simp only [hf]
    rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hp' := hp.mul_left 4
  calc ∑' p : NZ, ((hexNat p.1 : ℝ) ^ 2)⁻¹ ≤ ∑' p : NZ, 4 * (f p.1.1 * f p.1.2) :=
        (summable_hex_inv_pow (k := 2) le_rfl).tsum_le_tsum hle (hp'.subtype _)
    _ ≤ ∑' p : ℤ × ℤ, 4 * (f p.1 * f p.2) :=
        Summable.tsum_subtype_le (fun p : ℤ × ℤ => 4 * (f p.1 * f p.2)) {p | p ≠ 0}
          (fun p => mul_nonneg (by norm_num) (mul_nonneg (hf0 _) (hf0 _))) hp'
    _ = 4 * ((∑' n, f n) * ∑' n, f n) := by rw [tsum_mul_left, h1]
    _ ≤ 4 * (5 * 5) := mul_le_mul_of_nonneg_left (mul_le_mul h5 h5 h0 (by norm_num)) (by norm_num)
    _ = 100 := by norm_num

/-! ### Convex sets of lattice points -/

/-- `S` contains every lattice point of each segment between two of its points. -/
def LatConvex (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r : ℤ × ℤ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → 0 < a + b →
    (a + b) * r.1 = a * p.1 + b * q.1 → (a + b) * r.2 = a * p.2 + b * q.2 → r ∈ S

/-- The determinant of two lattice vectors. -/
def dt (v p : ℤ × ℤ) : ℤ := v.1 * p.2 - v.2 * p.1

lemma exits_inj {S : Finset (ℤ × ℤ)} (hS : LatConvex S) {v p q : ℤ × ℤ} (hp : p ∈ S) (hq : q ∈ S)
    (hp' : p + v ∉ S) (hq' : q + v ∉ S) {c : ℤ} (h1 : q.1 = p.1 + c * v.1)
    (h2 : q.2 = p.2 + c * v.2) : p = q := by
  rcases lt_trichotomy c 0 with h | h | h
  · refine absurd (hS q hq p hp (q + v) (-c - 1) 1 (by omega) (by omega) (by omega) ?_ ?_) hq'
    · rw [Prod.fst_add, h1]; ring
    · rw [Prod.snd_add, h2]; ring
  · rw [h, zero_mul, add_zero] at h1 h2
    exact Prod.ext h1.symm h2.symm
  · refine absurd (hS p hp q hq (p + v) (c - 1) 1 (by omega) (by omega) (by omega) ?_ ?_) hp'
    · rw [Prod.fst_add, h1]; ring
    · rw [Prod.snd_add, h2]; ring

lemma exits_card_aux {S : Finset (ℤ × ℤ)} (hS : LatConvex S) {v : ℤ × ℤ} {W m : ℕ} (hm : 0 < m)
    (hW : ∀ p ∈ S, ∀ q ∈ S, dt v p - dt v q ≤ W) (g : ℤ × ℤ → ℤ)
    (hg : ∀ p q, dt v p = dt v q → g p % m = g q % m →
      ∃ c : ℤ, q.1 = p.1 + c * v.1 ∧ q.2 = p.2 + c * v.2) :
    (S.filter fun p => p + v ∉ S).card ≤ (W + 1) * m := by
  classical
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨p0, hp0, hmin⟩ := S.exists_min_image (dt v) h
  have hcard : (Finset.range (W + 1) ×ˢ Finset.range m).card = (W + 1) * m := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  rw [← hcard]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine Finset.card_le_card_of_injOn (fun p => ((dt v p - dt v p0).toNat, (g p % m).toNat)) ?_ ?_
  · intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have h1 := hW p hpS p0 hp0
    have h2 := Int.emod_lt_of_pos (g p) hm'
    have h3 := Int.emod_nonneg (g p) hm'.ne'
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    constructor <;> omega
  · intro p hp q hq h
    obtain ⟨hpS, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    have h1 := hmin p hpS
    have h2 := hmin q hqS
    have h3 := Int.emod_nonneg (g p) hm'.ne'
    have h4 := Int.emod_nonneg (g q) hm'.ne'
    obtain ⟨c, c1, c2⟩ := hg p q (by omega) (by omega)
    exact exits_inj hS hpS hqS hp' hq' c1 c2

/-- For a lattice vector `v`, at most `1.155 √h (W + 1)` points of `S` leave `S` under the shift by
`v`, where `h = hexNat v` and `W` bounds the determinants. -/
lemma exits_card {S : Finset (ℤ × ℤ)} (hS : LatConvex S) {v : ℤ × ℤ} (hv : v ≠ 0) {W : ℕ}
    (hW : ∀ p ∈ S, ∀ q ∈ S, dt v p - dt v q ≤ W) :
    ((S.filter fun p => p + v ∉ S).card : ℝ) ≤ 1.155 * √(hexNat v) * (W + 1) := by
  have hc := hexNat_cast v
  have hh : (0 : ℝ) ≤ hexNat v := Nat.cast_nonneg _
  have key : ∀ (z : ℤ), (z : ℝ) ^ 2 ≤ 4 / 3 * hexNat v → (z.natAbs : ℝ) ≤ 1.155 * √(hexNat v) := by
    intro z hz
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hh]
    norm_num at hz ⊢
    linarith
  have fin : ∀ m : ℕ, (m : ℝ) ≤ 1.155 * √(hexNat v) →
      (S.filter fun p => p + v ∉ S).card ≤ (W + 1) * m →
      ((S.filter fun p => p + v ∉ S).card : ℝ) ≤ 1.155 * √(hexNat v) * (W + 1) := by
    intro m hm h
    have h1 : ((S.filter fun p => p + v ∉ S).card : ℝ) ≤ (W + 1) * m := by exact_mod_cast h
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
    refine fin v.2.natAbs (key v.2 ?_) (exits_card_aux hS (Int.natAbs_pos.mpr h2) hW Prod.snd
      fun p q h3 h4 => ?_)
    · rw [hc]; nlinarith [sq_nonneg (2 * (v.1 : ℝ) + v.2)]
    · obtain ⟨c, hc⟩ : v.2 ∣ q.2 - p.2 := by
        rw [← Int.natAbs_dvd]; exact Int.ModEq.dvd h4
      unfold dt at h3
      rw [h1] at h3 ⊢
      refine ⟨c, ?_, by linarith⟩
      have h5 : v.2 * (q.1 - p.1) = 0 := by linarith
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h h2
      · linarith
  · refine fin v.1.natAbs (key v.1 ?_) (exits_card_aux hS (Int.natAbs_pos.mpr h1) hW Prod.fst
      fun p q h3 h4 => ?_)
    · rw [hc]; nlinarith [sq_nonneg (2 * (v.2 : ℝ) + v.1)]
    · obtain ⟨c, hc⟩ : v.1 ∣ q.1 - p.1 := by
        rw [← Int.natAbs_dvd]; exact Int.ModEq.dvd h4
      unfold dt at h3
      refine ⟨c, by linarith, ?_⟩
      have h5 : v.1 * (q.2 - p.2 - c * v.2) = 0 := by linear_combination v.2 * hc - h3
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h h1
      · linarith

/-- A lattice convex set contains lattice convex sets of every smaller cardinality. -/
lemma exists_initial {P0 : Finset (ℤ × ℤ)} (hP : LatConvex P0) {N : ℕ} (hN : N ≤ P0.card) :
    ∃ S ⊆ P0, S.card = N ∧ LatConvex S := by
  classical
  set K : ℤ := 1 + 2 * ∑ p ∈ P0, |p.2| with hK
  have hKb : ∀ p ∈ P0, 2 * |p.2| < K := by
    intro p hp
    have : |p.2| ≤ ∑ p ∈ P0, |p.2| :=
      Finset.single_le_sum (f := fun p : ℤ × ℤ => |p.2|) (fun _ _ => abs_nonneg _) hp
    omega
  set f : ℤ × ℤ → ℤ := fun p => K * p.1 + p.2 with hf
  have hinj : ∀ p ∈ P0, ∀ q ∈ P0, f p = f q → p = q := by
    intro p hp q hq h
    simp only [hf] at h
    have h1 := hKb p hp
    have h2 := hKb q hq
    have h3 : K * (p.1 - q.1) = q.2 - p.2 := by linarith
    have h4 : |q.2 - p.2| < K := by
      refine lt_of_le_of_lt (abs_sub _ _) ?_
      omega
    have h5 : q.2 - p.2 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, h3.symm⟩ h4
    have hK0 : K ≠ 0 := by have := abs_nonneg p.2; omega
    rw [h5] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hK0
    · exact Prod.ext (by linarith) (by linarith)
  have key : ∀ n : ℕ, ∀ P ⊆ P0, LatConvex P → P.card = N + n →
      ∃ S ⊆ P, S.card = N ∧ LatConvex S := by
    intro n
    induction n with
    | zero => exact fun P _ h1 h2 => ⟨P, Finset.Subset.refl _, h2, h1⟩
    | succ n ih =>
      intro P hPP h1 h2
      have hne : P.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hm, hmax⟩ := P.exists_max_image f hne
      obtain ⟨S, hS, h3, h4⟩ := ih (P.erase m) ((Finset.erase_subset _ _).trans hPP) (by
        intro p hp q hq r a b ha hb hab e1 e2
        obtain ⟨hpm, hpP⟩ := Finset.mem_erase.mp hp
        obtain ⟨hqm, hqP⟩ := Finset.mem_erase.mp hq
        refine Finset.mem_erase.mpr ⟨fun hr => ?_, h1 p hpP q hqP r a b ha hb hab e1 e2⟩
        have g1 : f p < f m := lt_of_le_of_ne (hmax p hpP)
          fun h => hpm (hinj p (hPP hpP) m (hPP hm) h)
        have g2 : f q < f m := lt_of_le_of_ne (hmax q hqP)
          fun h => hqm (hinj q (hPP hqP) m (hPP hm) h)
        have g3 : (a + b) * f m = a * f p + b * f q := by
          rw [← hr]; simp only [hf]; linear_combination K * e1 + e2
        rcases ha.eq_or_lt with h | h
        · have : 0 < b := by omega
          nlinarith
        · nlinarith) (by rw [Finset.card_erase_of_mem hm]; omega)
      exact ⟨S, hS.trans (Finset.erase_subset _ _), h3, h4⟩
  exact key (P0.card - N) P0 (Finset.Subset.refl _) hP (by omega)

/-! ### The excess -/

section

variable {t : ℝ}

lemma spc_inv (ht : 1 ≤ t) : (spc t ^ 6)⁻¹ = t * A6 := by
  rw [spc_pow_six ht, inv_div, A6, div_eq_mul_inv]

lemma V_spc (ht : 1 ≤ t) (v : ℤ × ℤ) : V ‖triPoint (spc t) v‖ =
    (t * A6) ^ 2 * ((hexNat v : ℝ) ^ 6)⁻¹ - 2 * (t * A6) * ((hexNat v : ℝ) ^ 3)⁻¹ := by
  have h1 : ‖triPoint (spc t) v‖ ^ 6 = spc t ^ 6 * (hexNat v : ℝ) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, norm_triPoint_sq, mul_pow, ← pow_mul]
  have h2 : ((hexNat v : ℝ) ^ 6)⁻¹ = ((hexNat v : ℝ) ^ 3)⁻¹ ^ 2 := by rw [inv_pow, ← pow_mul]
  rw [V_eq_sq, h1, mul_inv, spc_inv ht, h2]
  ring

/-- Sums over the lattice of functions vanishing at the origin. -/
lemma tsum_nz {G : ℤ × ℤ → ℝ} (h0 : G 0 = 0) (hs : Summable fun p : NZ => G p.1) :
    Summable G ∧ ∑' v, G v = ∑' p : NZ, G p.1 := by
  have hinj : Function.Injective (Subtype.val : NZ → ℤ × ℤ) := Subtype.val_injective
  have hsupp : Function.support G ⊆ Set.range (Subtype.val : NZ → ℤ × ℤ) := by
    intro v hv
    exact ⟨⟨v, fun h => hv (h ▸ h0)⟩, rfl⟩
  refine ⟨(hinj.summable_iff fun v hv => ?_).mp hs, (hinj.tsum_eq hsupp).symm⟩
  by_contra h; exact hv (hsupp h)

/-- The energy of the lattice of spacing `a t^{-1/6}`. -/
lemma tsum_V_spc (ht : 1 ≤ t) : Summable (fun v => V ‖triPoint (spc t) v‖) ∧
    ∑' v, V ‖triPoint (spc t) v‖ = 2 * (eTri + |eTri| * (t - 1) ^ 2) := by
  have s6 := summable_hex_inv_pow (k := 6) (by norm_num)
  have s3 := summable_hex_inv_pow (k := 3) (by norm_num)
  have h0 : V ‖triPoint (spc t) 0‖ = 0 := by rw [triPoint_zero, norm_zero, V_zero]
  have hs : Summable fun p : NZ => V ‖triPoint (spc t) p.1‖ :=
    ((s6.mul_left _).sub (s3.mul_left _)).congr fun p => (V_spc ht p.1).symm
  obtain ⟨h1, h2⟩ := tsum_nz (G := fun v => V ‖triPoint (spc t) v‖) h0 hs
  refine ⟨h1, ?_⟩
  rw [h2, tsum_congr fun p : NZ => V_spc ht p.1, (s6.mul_left _).tsum_sub (s3.mul_left _),
    tsum_mul_left, tsum_mul_left, ← zetaA2_twelve, ← zetaA2_six, abs_of_neg eTri_neg]
  have h3 : A6 * zetaA2 12 = zetaA2 6 := by
    have := z12_bounds.1
    rw [A6_eq, div_mul_cancel₀]; intro h; rw [h] at this; norm_num at this
  have h4 := neg_two_eTri
  linear_combination t ^ 2 * A6 * h3 - (t ^ 2 - 2 * t) * h4

/-- The excess of a convex piece `S` of the lattice of spacing `a t^{-1/6}`. -/
theorem excess_lattice_le {N : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ 2) {S : Finset (ℤ × ℤ)}
    (hS : LatConvex S) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, ∀ v, ((dt v p - dt v q : ℤ) : ℝ) ≤ √(hexNat v) * D)
    (e : Fin N ≃ S) :
    excess (fun i => triPoint (spc t) (e i).1) ≤
      N * |eTri| * (t - 1) ^ 2 + 115.5 * (t * A6) * (D + 1) := by
  classical
  have hA := A6_pos
  have hA2 := A6_bounds.2
  set G : ℤ × ℤ → ℝ := fun v => V ‖triPoint (spc t) v‖ with hG
  obtain ⟨hGs, hGt⟩ := tsum_V_spc ht
  have hG0 : G 0 = 0 := by simp only [hG]; rw [triPoint_zero, norm_zero, V_zero]
  have hcard : S.card = N := by
    have := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_coe] at this; exact this.symm
  set s : ℝ := t * A6 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 4 := by
    have := mul_le_mul ht2 hA2 hA.le (by norm_num)
    norm_num at this; linarith
  -- the energy as a sum over `S`
  have h1 : 2 * energy (fun i => triPoint (spc t) (e i).1) = ∑ p ∈ S, ∑ q ∈ S, G (q - p) := by
    rw [← sum_offdiag]
    have h2 : ∀ i, ∑ j ∈ Finset.univ.erase i,
        V ‖triPoint (spc t) (e i).1 - triPoint (spc t) (e j).1‖ = ∑ q ∈ S, G (q - (e i).1) := by
      intro i
      have h3 : V ‖triPoint (spc t) (e i).1 - triPoint (spc t) (e i).1‖ = 0 := by
        rw [sub_self, norm_zero, V_zero]
      rw [Finset.sum_erase Finset.univ
        (f := fun j => V ‖triPoint (spc t) (e i).1 - triPoint (spc t) (e j).1‖) h3, ← Finset.sum_coe_sort S,
        ← Equiv.sum_comp e fun q : S => G (q.1 - (e i).1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hG]
      rw [norm_sub_rev, triPoint_sub]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e fun p : S => ∑ q ∈ S, G (q - p.1)
  -- each inner sum over all lattice vectors
  set ψ : ℤ × ℤ → ℤ × ℤ → ℝ := fun p v => if p + v ∉ S then |G v| else 0 with hψ
  have hGa : Summable fun v => |G v| := hGs.abs
  have hψs : ∀ p, Summable (ψ p) := fun p =>
    Summable.of_nonneg_of_le (fun v => by simp only [hψ]; split <;> positivity)
      (fun v => by simp only [hψ]; split; exacts [le_rfl, abs_nonneg _]) hGa
  have h2 : ∀ p, ∑ q ∈ S, G (q - p) ≤ ∑' v, G v + ∑' v, ψ p v := by
    intro p
    have h3 : ∑ q ∈ S, G (q - p) = ∑' v, if p + v ∈ S then G v else 0 := by
      rw [← (Equiv.addLeft (-p)).tsum_eq (fun v => if p + v ∈ S then G v else 0),
        tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun q hq => ?_
        have e1 : p + (Equiv.addLeft (-p)) q = q := by simp
        have e2 : (Equiv.addLeft (-p)) q = q - p := by simp [sub_eq_neg_add]
        rw [e1, if_pos hq, e2]
      · intro q hq
        have e1 : p + (Equiv.addLeft (-p)) q = q := by simp
        rw [e1, if_neg hq]
    rw [h3, ← hGs.tsum_add (hψs p)]
    refine Summable.tsum_le_tsum (fun v => ?_) ?_ (hGs.add (hψs p))
    · simp only [hψ]
      by_cases h : p + v ∈ S
      · rw [if_pos h, if_neg (not_not.mpr h), add_zero]
      · rw [if_neg h, if_pos h]; linarith [neg_abs_le (G v)]
    · refine Summable.of_norm_bounded hGa fun v => ?_
      split
      · exact le_rfl
      · rw [norm_zero]; exact abs_nonneg _
  -- the boundary sum
  set B : ℤ × ℤ → ℝ := fun v => 2.31 * s * (D + 1) *
    (if v = 0 then 0 else ((hexNat v : ℝ) ^ 2)⁻¹) with hB
  have s2 := summable_hex_inv_pow (k := 2) le_rfl
  have hB' : ∀ p : NZ, B p.1 = 2.31 * s * (D + 1) * ((hexNat p.1 : ℝ) ^ 2)⁻¹ := fun p => by
    simp only [hB]; rw [if_neg p.2]
  obtain ⟨hBs, hBt⟩ := tsum_nz (G := B) (by simp [hB])
    ((s2.mul_left (2.31 * s * (D + 1))).congr fun p => (hB' p).symm)
  have hBle : ∑' v, B v ≤ 231 * s * (D + 1) := by
    rw [hBt, tsum_congr hB', tsum_mul_left]
    have := mul_le_mul_of_nonneg_left hex_sq_sum (show 0 ≤ 2.31 * s * (D + 1) by positivity)
    norm_num at this ⊢; linarith
  have h3 : ∑ p ∈ S, ∑' v, ψ p v ≤ ∑' v, B v := by
    rw [← Summable.tsum_finsetSum fun p _ => hψs p]
    refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun p _ => hψs p) hBs
    have h4 : ∑ p ∈ S, ψ p v = ((S.filter fun p => p + v ∉ S).card : ℝ) * |G v| := by
      simp only [hψ]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h4]
    by_cases hv : v = 0
    · simp only [hB, hv, hG0, abs_zero, mul_zero, if_true, le_refl]
    have hn : (1 : ℝ) ≤ hexNat v := one_le_hexNat ⟨v, hv⟩
    simp only [hB]
    rw [if_neg hv]
    set n : ℝ := (hexNat v : ℝ) with hnd
    have hn0 : 0 < n := by linarith
    have hr : √n ^ 2 = n := Real.sq_sqrt hn0.le
    have hr1 : 1 ≤ √n := Real.one_le_sqrt.mpr hn
    -- the number of exits
    have g1 : ((S.filter fun p => p + v ∉ S).card : ℝ) ≤ 1.155 * n * (D + 1) := by
      have g2 := exits_card hS hv (W := ⌊√n * D⌋₊) fun p hp q hq => by
        have g3 := hdiam p hp q hq v
        have g4 : (0 : ℝ) ≤ √n * D := by positivity
        rcases le_or_gt (dt v p - dt v q) 0 with h | h
        · exact h.trans (Nat.cast_nonneg _)
        · have g5 : (dt v p - dt v q).toNat ≤ ⌊√n * D⌋₊ := by
            refine Nat.le_floor ?_
            have g6 : ((dt v p - dt v q).toNat : ℝ) = ((dt v p - dt v q : ℤ) : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg h.le
            rw [g6]; exact g3
          omega
      refine g2.trans ?_
      have g3 : (⌊√n * D⌋₊ : ℝ) ≤ √n * D := Nat.floor_le (by positivity)
      have g4 : (⌊√n * D⌋₊ : ℝ) + 1 ≤ √n * (D + 1) := by linarith
      calc 1.155 * √n * ((⌊√n * D⌋₊ : ℝ) + 1) ≤ 1.155 * √n * (√n * (D + 1)) :=
            mul_le_mul_of_nonneg_left g4 (by positivity)
        _ = 1.155 * √n ^ 2 * (D + 1) := by ring
        _ = _ := by rw [hr]
    -- the size of the potential
    have g5 : |G v| ≤ 2 * s * (n ^ 3)⁻¹ := by
      simp only [hG]
      rw [V_spc ht, ← hs, ← hnd]
      set y := (n ^ 3)⁻¹ with hy
      have hy0 : 0 < y := by positivity
      have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn)
      have e6 : (n ^ 6)⁻¹ = y ^ 2 := by rw [hy, inv_pow, ← pow_mul]
      rw [e6, abs_le]
      have g6 : 0 ≤ s * y := by positivity
      have g7 : s * y ≤ 4 := by
        have := mul_le_mul hs1 hy1 hy0.le (by norm_num); linarith
      constructor
      · nlinarith [sq_nonneg (s * y)]
      · nlinarith
    calc ((S.filter fun p => p + v ∉ S).card : ℝ) * |G v| ≤
          1.155 * n * (D + 1) * (2 * s * (n ^ 3)⁻¹) :=
          mul_le_mul g1 g5 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; norm_num
  have h4 : 2 * energy (fun i => triPoint (spc t) (e i).1) ≤
      N * (2 * (eTri + |eTri| * (t - 1) ^ 2)) + 231 * s * (D + 1) := by
    rw [h1]
    refine (Finset.sum_le_sum fun p _ => h2 p).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    simp only [hG]
    rw [hGt]
    linarith [h3.trans hBle]
  unfold excess
  norm_num at h4 ⊢
  linarith

end

end LJ.Local
