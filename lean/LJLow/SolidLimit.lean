import LJLow.SolidLower

/-!
# The limit `M → ∞`: the lower bound `(A_l)`

`solid_lower`: `(A_l)` for connected regions; `solid_lower_all`: for all finite sets.
`pU β l U` is the upper limit of `M⁻² log S_U(Q_M)`.
-/

namespace LJ.Low

open Finset Filter
open SimpleGraph (Reachable Adj)

variable {β l : ℝ} {U : Finset Site → ℝ}

/-! ### A priori bounds -/

lemma tau_gr_one_le (C : Finset Site) : (1 : ℝ) ≤ tau (gr (C : Set Site)) := by
  exact_mod_cast tau_pos (gr_edgeSet_finite C.finite_toSet)

lemma wz_le (C : Finset Site) : wz β l C ≤ Real.exp (l * C.card - β / 2 * bd (C : Set Site)) :=
  div_le_self (Real.exp_pos _).le (tau_gr_one_le C)

lemma bd_le_four (E : Finset Site) : bd (E : Set Site) ≤ 4 * E.card := by
  have := bd_add_cr E; omega

lemma bd_nonempty {E : Finset Site} (hE : E.Nonempty) : (4 : ℝ) ≤ bd (E : Set Site) := by
  exact_mod_cast four_le_bd E.finite_toSet (coe_nonempty.mpr hE)

lemma bd_empty : bd ((∅ : Finset Site) : Set Site) = 0 := by simp [bd, bondsOf]

lemma log_SS_le (hβ : 0 ≤ β) (hU0 : ∀ H, 0 ≤ U H)
    (hU : ∀ H : Finset Site, U H ≤ Real.exp ((l + 1) * H.card + β / 2 * bd (H : Set Site)))
    (E : Finset Site) : Real.log (SS β l U E) ≤ (l + 2) * E.card := by
  have h1 : ∀ C ∈ Sol E, wz β l C * ∏ H ∈ scs (E \ C), U H ≤ Real.exp ((l + 1) * E.card) := by
    intro C hC
    rw [mem_Sol] at hC
    have h2 : ∏ H ∈ scs (E \ C), U H ≤
        Real.exp (∑ H ∈ scs (E \ C), ((l + 1) * H.card + β / 2 * bd (H : Set Site))) := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun H _ => hU0 H) fun H _ => hU H
    refine (mul_le_mul (wz_le C) h2 (prod_nonneg fun H _ => hU0 H) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, sum_add_distrib, ← mul_sum, ← mul_sum]
    have h3 : (E.card : ℝ) = C.card + ∑ H ∈ scs (E \ C), (H.card : ℝ) := by exact_mod_cast hC.card_eq
    have h4 : (bd (C : Set Site) : ℝ) =
        bd (E : Set Site) + ∑ H ∈ scs (E \ C), (bd (H : Set Site) : ℝ) := by exact_mod_cast hC.bd_eq
    rw [h3, h4]
    have h5 : (0 : ℝ) ≤ β / 2 * bd (E : Set Site) := by positivity
    have h6 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
    linarith
  have h2 : (Sol E).card ≤ 2 ^ E.card := by
    rw [← card_powerset]
    exact card_le_card fun C hC => mem_powerset.mpr (mem_Sol.mp hC).sub
  have h3 : SS β l U E ≤ Real.exp ((l + 2) * E.card) := by
    calc SS β l U E ≤ ∑ C ∈ Sol E, Real.exp ((l + 1) * E.card) := sum_le_sum h1
      _ = ((Sol E).card : ℝ) * Real.exp ((l + 1) * E.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (E.card : ℝ) * Real.exp ((l + 1) * E.card) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc ((Sol E).card : ℝ) ≤ (2 : ℝ) ^ E.card := by exact_mod_cast h2
            _ ≤ Real.exp 1 ^ E.card :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
            _ = _ := by rw [← Real.exp_nat_mul, mul_one]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc _ ≤ Real.log (Real.exp ((l + 2) * E.card)) := Real.log_le_log (SS_pos hU0 E) h3
    _ = _ := Real.log_exp _

lemma log_SS_ge (hU0 : ∀ H, 0 ≤ U H) (E : Finset Site) :
    (l - hst) * E.card - β / 2 * bd (E : Set Site) ≤ Real.log (SS β l U E) := by
  have h1 := Real.log_le_log (wz_pos (β := β) (l := l) E) (wz_le_SS hU0 E)
  rw [wz, Real.log_div (Real.exp_pos _).ne' (tau_gr_pos E).ne', Real.log_exp] at h1
  have h2 := log_tau_le_card E
  linarith

/-! ### The upper limit -/

/-- `M⁻² log S_U(Q_M)`. -/
noncomputable def fU (β l : ℝ) (U : Finset Site → ℝ) (M : ℕ) : ℝ :=
  Real.log (SS β l U (box M)) / (M : ℝ) ^ 2

/-- The upper limit of `M⁻² log S_U(Q_M)`. -/
noncomputable def pU (β l : ℝ) (U : Finset Site → ℝ) : ℝ := limsup (fU β l U) atTop

lemma bd_box_le (M : ℕ) : bd (box M : Set Site) ≤ 4 * M := by
  have h1 : ((box M ×ˢ dirs).filter fun e => e.1 + e.2 ∉ box M) ⊆
      ((Icc (1 : ℤ) M).image fun t => (((M : ℤ), t), ((1, 0) : Site))) ∪
      ((Icc (1 : ℤ) M).image fun t => ((t, (M : ℤ)), ((0, 1) : Site))) ∪
      ((Icc (1 : ℤ) M).image fun t => (((1 : ℤ), t), ((-1, 0) : Site))) ∪
      ((Icc (1 : ℤ) M).image fun t => ((t, (1 : ℤ)), ((0, -1) : Site))) := by
    rintro ⟨⟨a, b⟩, d⟩ h
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    rw [mem_box] at h3
    simp only [mem_box, Prod.fst_add, Prod.snd_add] at h2 h3
    simp only [mem_union, mem_image, mem_Icc, Prod.mk.injEq]
    rcases mem_dirs.mp h4 with h5 | h5 | h5 | h5 <;> (obtain rfl : d = _ := h5) <;>
      simp only at h2
    · exact Or.inl (Or.inl (Or.inl ⟨b, by omega, ⟨by omega, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨a, by omega, ⟨rfl, by omega⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨b, by omega, ⟨by omega, rfl⟩, rfl⟩)
    · exact Or.inr ⟨a, by omega, ⟨rfl, by omega⟩, rfl⟩
  have h0 : (Icc (1 : ℤ) M).card = M := by simp
  have h2 : ∀ f : ℤ → Site × Site, ((Icc (1 : ℤ) M).image f).card ≤ M := fun f => by
    conv_rhs => rw [← h0]
    exact card_image_le
  rw [bd_eq_card]
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h3 := h2 fun t => ((t, (1 : ℤ)), ((0, -1) : Site))
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (h2 _) (h2 _))) (h2 _))) h3).trans (le_of_eq (by ring))

lemma fU_le (hβ : 0 ≤ β) (hU0 : ∀ H, 0 ≤ U H)
    (hU : ∀ H : Finset Site, U H ≤ Real.exp ((l + 1) * H.card + β / 2 * bd (H : Set Site)))
    {M : ℕ} (hM : 1 ≤ M) : fU β l U M ≤ l + 2 := by
  have h1 : (0 : ℝ) < (M : ℝ) ^ 2 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have h2 := log_SS_le hβ hU0 hU (box M)
  rw [card_box] at h2
  rw [fU, div_le_iff₀ h1]
  push_cast at h2
  exact h2

lemma le_fU (hβ : 0 ≤ β) (hU0 : ∀ H, 0 ≤ U H) {M : ℕ} (hM : 1 ≤ M) :
    l - hst - 2 * β / M ≤ fU β l U M := by
  have h0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h2 := log_SS_ge (β := β) (l := l) hU0 (box M)
  have h3 : (bd (box M : Set Site) : ℝ) ≤ 4 * M := by exact_mod_cast bd_box_le M
  rw [card_box] at h2
  push_cast at h2
  rw [fU, le_div_iff₀ h1]
  have h4 : (l - hst - 2 * β / M) * (M : ℝ) ^ 2 = (l - hst) * (M : ℝ) ^ 2 - β / 2 * (4 * M) := by
    field_simp
    ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ β / 2)
  linarith

section limsup

variable (hβ : 0 ≤ β) (hU0 : ∀ H, 0 ≤ U H)
  (hU : ∀ H : Finset Site, U H ≤ Real.exp ((l + 1) * H.card + β / 2 * bd (H : Set Site)))
include hβ hU0 hU

lemma fU_bdd : IsBoundedUnder (· ≤ ·) atTop (fU β l U) :=
  ⟨l + 2, eventually_map.mpr ((eventually_ge_atTop 1).mono fun _ hM => fU_le hβ hU0 hU hM)⟩

omit hU in
lemma fU_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fU β l U) := by
  refine ⟨l - hst - 2 * β, eventually_map.mpr ((eventually_ge_atTop 1).mono fun M hM => ?_)⟩
  refine le_trans ?_ (le_fU hβ hU0 hM)
  have h0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have : 2 * β / M ≤ 2 * β := div_le_self (by linarith) h0
  linarith

omit hU in
lemma pU_le {c : ℝ} (h : ∀ᶠ M : ℕ in atTop, fU β l U M ≤ c) : pU β l U ≤ c :=
  limsup_le_of_le (fU_bdd_below hβ hU0).isCoboundedUnder_le h

lemma le_pU {c : ℝ} (h : ∀ᶠ M : ℕ in atTop, c ≤ fU β l U M) : c ≤ pU β l U :=
  le_limsup_of_frequently_le h.frequently (fU_bdd hβ hU0 hU)

omit hU in
lemma pU_frequently {δ : ℝ} (hδ : 0 < δ) : ∃ᶠ M : ℕ in atTop, pU β l U - δ < fU β l U M :=
  frequently_lt_of_lt_limsup (fU_bdd_below hβ hU0).isCoboundedUnder_le (by
    show pU β l U - δ < pU β l U; linarith)

lemma pU_eventually {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ M : ℕ in atTop, fU β l U M < pU β l U + δ :=
  eventually_lt_of_limsup_lt (by show pU β l U < pU β l U + δ; linarith) (fU_bdd hβ hU0 hU)

lemma le_pU_self : l - hst ≤ pU β l U := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  suffices l - hst - δ ≤ pU β l U by linarith
  refine le_pU hβ hU0 hU ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * β / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with M hM
  refine le_trans ?_ (le_fU hβ hU0 ((le_max_right _ _).trans hM))
  have h0 : (0 : ℝ) < M := by exact_mod_cast (le_max_right N 1).trans hM
  have h1 : (N : ℝ) ≤ M := by exact_mod_cast (le_max_left N 1).trans hM
  have : 2 * β / M ≤ δ := by
    rw [div_le_iff₀ h0]
    have := (div_lt_iff₀ hδ).mp (hN.trans_le h1)
    linarith
  linarith

lemma pU_le_self : pU β l U ≤ l + 2 :=
  pU_le hβ hU0 ((eventually_ge_atTop 1).mono fun _ hM => fU_le hβ hU0 hU hM)

end limsup

/-! ### The lower bound -/

lemma log_sq_le {M : ℕ} (hM : 1 ≤ M) : Real.log ((M : ℝ) ^ 2) ≤ 4 * √(M : ℝ) := by
  have h0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.mpr h0
  have h2 : (M : ℝ) ^ 2 = √(M : ℝ) ^ 4 := by
    have := Real.sq_sqrt h0.le
    calc (M : ℝ) ^ 2 = (√(M : ℝ) ^ 2) ^ 2 := by rw [this]
      _ = _ := by ring
  rw [h2, Real.log_pow]
  have := Real.log_le_sub_one_of_pos h1
  push_cast
  linarith

/-- An elementary limit argument. -/
lemma limit_argument {a X c : ℝ} (hc : 0 ≤ c) (k : ℝ) (hk : 0 < k)
    (h : ∀ δ > 0, ∃ᶠ M : ℕ in atTop, k * ((a - δ) * (M : ℝ) ^ 2) ≤
      (M : ℝ) ^ 2 * X + c * (M * √(M : ℝ))) : k * a ≤ X := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδ : 0 < η / (2 * k) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * c / η) ^ 2)
  obtain ⟨M, h1, h2⟩ := ((h _ hδ).and_eventually (eventually_ge_atTop (max N 1))).exists
  have h0 : (0 : ℝ) < M := by exact_mod_cast (le_max_right N 1).trans h2
  have h3 : (2 * c / η) ^ 2 < M :=
    hN.trans_le (by exact_mod_cast (le_max_left N 1).trans h2)
  have h4 : 2 * c / η < √(M : ℝ) := Real.lt_sqrt_of_sq_lt h3
  have h5 : 2 * c < √(M : ℝ) * η := (div_lt_iff₀ hη).mp h4
  have h6 : √(M : ℝ) * √(M : ℝ) = M := Real.mul_self_sqrt h0.le
  have h7 : c * (M * √(M : ℝ)) ≤ η / 2 * (M : ℝ) ^ 2 := by
    have h8 : c * √(M : ℝ) ≤ η / 2 * M := by
      nlinarith [Real.sqrt_nonneg (M : ℝ)]
    calc c * (M * √(M : ℝ)) = M * (c * √(M : ℝ)) := by ring
      _ ≤ M * (η / 2 * M) := mul_le_mul_of_nonneg_left h8 h0.le
      _ = _ := by ring
  have h8 : k * ((a - η / (2 * k)) * (M : ℝ) ^ 2) = (k * a - η / 2) * (M : ℝ) ^ 2 := by
    field_simp
  rw [h8] at h1
  have h9 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h10 : (k * a - η / 2) * (M : ℝ) ^ 2 ≤ (X + η / 2) * (M : ℝ) ^ 2 := by linarith
  have := le_of_mul_le_mul_right h10 h9
  linarith

/-- **The estimate `(A_l)`** for connected regions. -/
theorem solid_lower {t p : ℝ} (hβ : 0 ≤ β) (hU : ∀ H, 0 ≤ U H) (hUt : ∀ x H, U (tr x H) = U H)
    (hUle : ∀ H : Finset Site, U H ≤ Real.exp ((l + 1) * H.card + β / 2 * bd (H : Set Site)))
    (ht : 5 ≤ t)
    (hP : ∀ M : ℕ, 1 ≤ M → ∀ H, U H * holeSum β l U (box M) H ≤
      Real.exp (-t * bd (H : Set Site)) * SS β l U (box M))
    (hp : ∀ δ > 0, ∃ᶠ M : ℕ in atTop, p - δ < fU β l U M)
    {E : Finset Site} (hne : E.Nonempty) (hE : PConn (E : Set Site)) :
    p * E.card - (β / 2 + 5) * bd (E : Set Site) ≤ Real.log (SS β l U E) := by
  obtain ⟨R, hR⟩ := exists_wins_bound hne
  set k : ℝ := (E.card : ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast card_pos.mpr hne
  set a := Real.log (SS β l U E) + 2 * (rim E).card with ha
  set b : ℝ := (bd (E : Set Site) : ℝ) with hb
  have hb4 : 4 ≤ b := bd_nonempty hne
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set c : ℝ := |a| * (4 * R) + 16 * R * k + |l| * k * (4 * R) + 64 * R * k with hc
  have hc0 : 0 ≤ c := by positivity
  have key : k * p ≤ a + β / 2 * b + Real.log 4 := by
    refine limit_argument hc0 k hk0 fun δ hδ => ?_
    refine ((hp δ hδ).and_eventually (eventually_ge_atTop (max (2 * R) 1))).mono ?_
    rintro M ⟨h1, h2⟩
    have hM1 : 1 ≤ M := (le_max_right _ _).trans h2
    have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    obtain ⟨h3, h4⟩ := hR M ((le_max_left _ _).trans h2)
    have h3' : ((winsBd E M).card : ℝ) ≤ 8 * R * M := by exact_mod_cast h3
    have h4' : (M : ℝ) ^ 2 ≤ (winsIn E M).card + 4 * R * M := by exact_mod_cast h4
    have h5' : ((winsIn E M).card : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast card_winsIn_le hne M
    have h6 := avg_bound hβ hM1 hne hE hU hUt hUle ht (hP M hM1)
    have hs1 : (1 : ℝ) ≤ √(M : ℝ) := by rw [Real.one_le_sqrt]; exact hM0
    have hMs : (M : ℝ) ≤ M * √(M : ℝ) := le_mul_of_one_le_right (by linarith) hs1
    have h7 : (p - δ) * (M : ℝ) ^ 2 ≤ Real.log (SS β l U (box M)) := by
      have h8 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      exact ((lt_div_iff₀ h8).mp h1).le
    have h8 : (winsIn E M).card * a ≤ (M : ℝ) ^ 2 * a + |a| * (4 * R) * M := by
      have h9 : ((winsIn E M).card - (M : ℝ) ^ 2) * a ≤ |a| * (4 * R * M) := by
        calc _ ≤ |((winsIn E M).card - (M : ℝ) ^ 2) * a| := le_abs_self _
          _ = |a| * |(winsIn E M).card - (M : ℝ) ^ 2| := by rw [abs_mul, mul_comm]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_le]; constructor <;> linarith
      linarith
    have h9 : ((winsBd E M).card : ℝ) * (2 * k) ≤ 16 * R * k * M := by
      have := mul_le_mul_of_nonneg_right h3' (by linarith : 0 ≤ 2 * k)
      linarith
    have h10 : |l| * k * ((M : ℝ) ^ 2 - (winsIn E M).card) ≤ |l| * k * (4 * R) * M := by
      have := mul_le_mul_of_nonneg_left (by linarith : (M : ℝ) ^ 2 - (winsIn E M).card ≤ 4 * R * M)
        (by positivity : 0 ≤ |l| * k)
      linarith
    have h11 : ((winsIn E M).card : ℝ) * (β / 2 * b) ≤ (M : ℝ) ^ 2 * (β / 2 * b) :=
      mul_le_mul_of_nonneg_right h5' (by positivity)
    have h12 : ((winsBd E M).card : ℝ) * k * (2 * Real.log ((M : ℝ) ^ 2)) ≤
        64 * R * k * (M * √(M : ℝ)) := by
      have h13 := log_sq_le hM1
      have h14 : 0 ≤ Real.log ((M : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ hM0)
      calc _ ≤ 8 * R * M * k * (2 * (4 * √(M : ℝ))) := by gcongr
        _ = _ := by ring
    have h13 : (|a| * (4 * R) + 16 * R * k + |l| * k * (4 * R)) * M ≤
        (|a| * (4 * R) + 16 * R * k + |l| * k * (4 * R)) * (M * √(M : ℝ)) :=
      mul_le_mul_of_nonneg_left hMs (by positivity)
    rw [errA] at h6
    have h14 := mul_le_mul_of_nonneg_left h7 hk0.le
    rw [hc]
    linarith
  have h1 : ((rim E).card : ℝ) ≤ 2 * b := by rw [hb]; exact_mod_cast rim_card_le E
  have h2 := log_four_le
  linarith

/-- The estimate `(A_l)` for all finite sets. -/
theorem lower_all {p C : ℝ} (hU : ∀ H, 0 ≤ U H)
    (h : ∀ E : Finset Site, E.Nonempty → PConn (E : Set Site) →
      p * E.card - C * bd (E : Set Site) ≤ Real.log (SS β l U E)) (E : Finset Site) :
    p * E.card - C * bd (E : Set Site) ≤ Real.log (SS β l U E) := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst hn
    rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h1 := wz_le_SS (β := β) (l := l) hU ∅
      have h2 : wz β l ∅ = 1 := by
        have : gr ((∅ : Finset Site) : Set Site) = ⊥ := by
          ext u v; simp [gr]
        rw [wz, this, tau_bot, bd_empty]
        simp
      rw [h2] at h1
      rw [bd_empty]
      simpa using Real.log_nonneg h1
    · set A := E.filter (· ∈ pcomp (E : Set Site) x) with hA
      have hAc : (A : Set Site) = pcomp (E : Set Site) x := by
        ext y; rw [hA, coe_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have hxA : x ∈ A := mem_filter.mpr ⟨hx, self_mem_compOf (mem_coe.mpr hx)⟩
      have hAE : A ⊆ E := filter_subset _ _
      have hAconn : PConn (A : Set Site) := by rw [hAc]; exact pcomp_pconn _ _
      have h1 := h A ⟨x, hxA⟩ hAconn
      have hlt : (E \ A).card < E.card :=
        card_lt_card ⟨sdiff_subset, fun hs => (mem_sdiff.mp (hs hx)).2 hxA⟩
      have h2 := ih _ hlt (E \ A) rfl
      have hnbr : ∀ u ∈ A, ∀ v ∈ E \ A, ¬ Nbr u v := by
        intro u hu v hv huv
        have h3 : u ∈ pcomp (E : Set Site) x := (mem_filter.mp hu).2
        exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
          compOf_adj h3 (mem_coe.mpr (mem_sdiff.mp hv).1) huv⟩)
      have h3 := SS_glue_far (β := β) (l := l) hU (disjoint_sdiff (s := A) (t := E)) hnbr
      rw [union_sdiff_of_subset hAE] at h3
      have h4 := Real.log_le_log (mul_pos (SS_pos hU A) (SS_pos hU (E \ A))) h3
      rw [Real.log_mul (SS_pos hU A).ne' (SS_pos hU _).ne'] at h4
      have h5 := bd_union (disjoint_sdiff (s := A) (t := E))
      rw [union_sdiff_of_subset hAE, cr_eq_zero hnbr] at h5
      have h6 : (bd (E : Set Site) : ℝ) = bd (A : Set Site) + bd ((E \ A : Finset Site) : Set Site) := by
        have : bd (E : Set Site) = bd (A : Set Site) + bd ((E \ A : Finset Site) : Set Site) := by
          simpa using h5
        rw [this, Nat.cast_add]
      have h7 : (E.card : ℝ) = A.card + (E \ A).card := by
        have h8 := card_sdiff_add_card_eq_card hAE
        rw [← h8]; push_cast; ring
      rw [h6, h7]
      linarith

end LJ.Low
