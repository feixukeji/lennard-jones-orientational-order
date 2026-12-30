import LJLow.Symbol
import LJLow.Linalg
import LJLow.MatrixTree
import LJLow.Glue
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

/-!
# Theorem 13.1, the left inequality

`log τ(C) ≤ 𝔥 |C| - b(C) / 4 - (𝔥 - 1)` for a finite connected set `C`.

The proof is the one of the paper in the language of determinants.  Let `S` be the covariance matrix of
the increments `ψ_x - ψ_o`, `x ∈ C`, of the free field on `ℤ²`, plus `1`.  Then
`log τ(C) + log det S ≤ tr ((Δ + e_o e_oᵀ) S) - |C| = 1 - b(C) / 4`, and `det S ≥ e^{-𝔥(|C| - 1)}` by
Jensen's inequality for the conditional variances (`jensen_two`).
-/

namespace LJ.Low

open MeasureTheory Real Set Matrix

/-! ### Integrals against `1 / sym` -/

lemma integrable_div_sym {f : ℝ × ℝ → ℝ} (hf : Continuous f) (K : ℝ)
    (h : ∀ k, |f k| ≤ K * sym k) : Integrable (fun k => f k / sym k) μ₂ := by
  refine (integrable_const K).mono' ?_ ?_
  · exact (hf.measurable.div continuous_sym.measurable).aestronglyMeasurable
  · filter_upwards [ae_sym_pos] with k hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk, div_le_iff₀ hk]
    exact h k

lemma integral_ch_div_sym : ∫ k, ‖ch 1 k.1 - 1‖ ^ 2 / sym k ∂μ₂ = 1 / 2 ∧
    ∫ k, ‖ch 1 k.2 - 1‖ ^ 2 / sym k ∂μ₂ = 1 / 2 := by
  have i1 : Integrable (fun k => ‖ch 1 k.1 - 1‖ ^ 2 / sym k) μ₂ := by
    refine integrable_div_sym (by fun_prop) 1 fun k => ?_
    rw [abs_of_nonneg (by positivity), one_mul]
    exact le_sym k
  have i2 : Integrable (fun k => ‖ch 1 k.2 - 1‖ ^ 2 / sym k) μ₂ := by
    refine integrable_div_sym (by fun_prop) 1 fun k => ?_
    rw [abs_of_nonneg (by positivity), one_mul, sym_eq]
    linarith [sq_nonneg ‖ch 1 k.1 - 1‖]
  have h1 : ∫ k, ‖ch 1 k.1 - 1‖ ^ 2 / sym k ∂μ₂ = ∫ k, ‖ch 1 k.2 - 1‖ ^ 2 / sym k ∂μ₂ := by
    have := integral_prod_swap (μ := μ₁) (ν := μ₁) fun k : ℝ × ℝ => ‖ch 1 k.2 - 1‖ ^ 2 / sym k
    rw [μ₂, ← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [Prod.snd_swap]
    rw [sym_eq, sym_eq, Prod.fst_swap, Prod.snd_swap, add_comm]
  have h2 : ∫ k, ‖ch 1 k.1 - 1‖ ^ 2 / sym k ∂μ₂ + ∫ k, ‖ch 1 k.2 - 1‖ ^ 2 / sym k ∂μ₂ = 1 := by
    rw [← integral_add i1 i2]
    have : ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ₂ = 1 := by simp
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [ae_sym_pos] with k hk
    rw [← add_div, ← sym_eq, div_self hk.ne']
  constructor <;> linarith

/-- `E (ψ_x - ψ_y)² = 1/2` for adjacent sites. -/
lemma integral_nbr {x y : Site} (h : Nbr x y) :
    ∫ k, ‖chS x k - chS y k‖ ^ 2 / sym k ∂μ₂ = 1 / 2 := by
  have key : ∀ {x d : Site}, (d = (1, 0) ∨ d = (0, 1)) →
      ∫ k, ‖chS x k - chS (x + d) k‖ ^ 2 / sym k ∂μ₂ = 1 / 2 := by
    intro x d hd
    have h1 : ∀ k, ‖chS x k - chS (x + d) k‖ = ‖chS d k - 1‖ := by
      intro k
      rw [chS_add, show chS x k - chS x k * chS d k = -(chS x k * (chS d k - 1)) by ring, norm_neg,
        norm_mul, norm_chS, one_mul]
    simp_rw [h1]
    rcases hd with rfl | rfl
    · simpa [chS] using integral_ch_div_sym.1
    · simpa [chS] using integral_ch_div_sym.2
  obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp h
  rcases hd with rfl | rfl | rfl | rfl
  · exact key (Or.inl rfl)
  · exact key (Or.inr rfl)
  · have := key (x := x + (-1, 0)) (Or.inl rfl)
    rw [add_assoc, show ((-1, 0) : Site) + (1, 0) = 0 from rfl, add_zero] at this
    simp_rw [norm_sub_rev (chS x _)]
    exact this
  · have := key (x := x + (0, -1)) (Or.inr rfl)
    rw [add_assoc, show ((0, -1) : Site) + (0, 1) = 0 from rfl, add_zero] at this
    simp_rw [norm_sub_rev (chS x _)]
    exact this

/-! ### Enumeration in the lexicographic order -/

/-- The lexicographic order, second coordinate first. -/
def SLt (x y : Site) : Prop := x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 < y.1)

lemma SLt.ne {x y : Site} (h : SLt x y) : x ≠ y := by
  rintro rfl
  rcases h with h | h
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h.2

/-- A finite nonempty set enumerated in increasing order. -/
lemma exists_enum (C : Finset Site) (hne : C.Nonempty) :
    ∃ m : ℕ, ∃ x : Fin (m + 1) → Site, C.card = m + 1 ∧ (∀ i j, i < j → SLt (x i) (x j)) ∧
      ∀ y, y ∈ C ↔ ∃ i, x i = y := by
  classical
  let f : Site ↪ ℤ ×ₗ ℤ := ⟨fun x => toLex (x.2, x.1), fun x y h => by
    have := toLex_inj.mp h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1⟩
  obtain ⟨m, hm⟩ : ∃ m, C.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
  have hm' : (C.map f).card = m + 1 := by rw [Finset.card_map, hm]
  let e := (C.map f).orderEmbOfFin hm'
  have he : ∀ i, ∃ y ∈ C, f y = e i := fun i =>
    Finset.mem_map.mp (Finset.orderEmbOfFin_mem _ hm' i)
  choose x hx hx' using he
  refine ⟨m, x, hm, fun i j hij => ?_, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have h1 : e i < e j := e.lt_iff_lt.mpr hij
    rw [← hx', ← hx'] at h1
    exact Prod.Lex.toLex_lt_toLex.mp h1
  · have h1 : f y ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
      exact Finset.mem_map_of_mem _ hy
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, f.injective ((hx' i).trans hi)⟩
  · rintro ⟨i, rfl⟩
    exact hx i

section enum

variable {m : ℕ} {x : Fin (m + 1) → Site}

lemma enum_injective (hx : ∀ i j, i < j → SLt (x i) (x j)) : Function.Injective x := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hx i j h).ne
  · exact h
  · exact absurd hij.symm (hx j i h).ne

/-! ### The covariance matrix -/

/-- `Re ((e_x - e_o) (e_y - e_o)^*)`. -/
noncomputable def cov (x : Fin (m + 1) → Site) (i j : Fin (m + 1)) (k : ℝ × ℝ) : ℝ :=
  ((chS (x i) k - chS (x 0) k) * (starRingEnd ℂ) (chS (x j) k - chS (x 0) k)).re

/-- The covariance matrix of the increments, plus `1`. -/
noncomputable def covMat (x : Fin (m + 1) → Site) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => ∫ k, cov x i j k / sym k ∂μ₂ + 1

lemma cov_comm (i j : Fin (m + 1)) (k : ℝ × ℝ) : cov x i j k = cov x j i k := by
  simp only [cov, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma continuous_cov (i j : Fin (m + 1)) : Continuous (cov x i j) := by
  unfold cov
  exact Complex.continuous_re.comp (((continuous_chS _).sub (continuous_chS _)).mul
    (Complex.continuous_conj.comp ((continuous_chS _).sub (continuous_chS _))))

lemma integrable_cov (i j : Fin (m + 1)) : Integrable (fun k => cov x i j k / sym k) μ₂ := by
  refine integrable_div_sym (continuous_cov i j)
    ((((x i).1 - (x 0).1 : ℤ) : ℝ) ^ 2 + (((x i).2 - (x 0).2 : ℤ) : ℝ) ^ 2 +
      ((((x j).1 - (x 0).1 : ℤ) : ℝ) ^ 2 + (((x j).2 - (x 0).2 : ℤ) : ℝ) ^ 2)) fun k => ?_
  have h1 := norm_chS_sub_sq (x i) (x 0) k
  have h2 := norm_chS_sub_sq (x j) (x 0) k
  have h3 : |cov x i j k| ≤ ‖chS (x i) k - chS (x 0) k‖ * ‖chS (x j) k - chS (x 0) k‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖chS (x i) k - chS (x 0) k‖ - ‖chS (x j) k - chS (x 0) k‖)]

/-- The quadratic form of `covMat`. -/
lemma covMat_quad (c : Fin (m + 1) → ℝ) : c ⬝ᵥ covMat x *ᵥ c =
    ∫ k, ‖∑ i, (c i : ℂ) * (chS (x i) k - chS (x 0) k)‖ ^ 2 / sym k ∂μ₂ + (∑ i, c i) ^ 2 := by
  have h1 : ∀ k, ‖∑ i, (c i : ℂ) * (chS (x i) k - chS (x 0) k)‖ ^ 2 / sym k =
      ∑ i, ∑ j, c i * c j * (cov x i j k / sym k) := by
    intro k
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    rw [cov]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_cov i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (integrable_cov _ j).const_mul _, integral_const_mul]
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  simp only [dotProduct, mulVec, covMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The conditional variances are at least `e^{-𝔥}`. -/
lemma covMat_chain (hx : ∀ i j, i < j → SLt (x i) (x j)) (i : Fin (m + 1)) (c : Fin (m + 1) → ℝ)
    (hci : c i = 1) (hc : ∀ j, i < j → c j = 0) :
    (if i = 0 then 1 else exp (-hst)) ≤ c ⬝ᵥ covMat x *ᵥ c := by
  have hnn : 0 ≤ ∫ k, ‖∑ i, (c i : ℂ) * (chS (x i) k - chS (x 0) k)‖ ^ 2 / sym k ∂μ₂ :=
    integral_nonneg fun k => div_nonneg (sq_nonneg _) (sym_nonneg k)
  rw [covMat_quad]
  split_ifs with hi
  · subst hi
    have h1 : ∑ j, c j = 1 := by
      rw [Finset.sum_eq_single 0, hci]
      · intro j _ hj; exact hc j (Fin.pos_of_ne_zero hj)
      · simp
    rw [h1]; linarith
  · -- the trigonometric polynomial with frequencies `x j`, `j ≤ i`, and `x 0`
    let n : Option (Fin (m + 1)) → Site := fun j => j.elim (x 0) fun j => if j ≤ i then x j else x i
    let a : Option (Fin (m + 1)) → ℂ := fun j => j.elim (-∑ j, (c j : ℂ)) fun j => (c j : ℂ)
    have hsum : ∀ k, ∑ j, a j * chS (n j) k = ∑ j, (c j : ℂ) * (chS (x j) k - chS (x 0) k) := by
      intro k
      rw [Fintype.sum_option]
      simp only [a, n, Option.elim]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have : ∑ j, (c j : ℂ) * chS (if j ≤ i then x j else x i) k = ∑ j, (c j : ℂ) * chS (x j) k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · rw [hc j (not_le.mp hj)]; simp
      rw [this]; ring
    have hint : Integrable (fun k => ‖∑ j, a j * chS (n j) k‖ ^ 2 / sym k) μ₂ := by
      have h1 : ∀ k, ‖∑ j, a j * chS (n j) k‖ ^ 2 / sym k =
          ∑ i, ∑ j, c i * c j * (cov x i j k / sym k) := by
        intro k
        rw [hsum, Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
          map_sum, Finset.sum_mul_sum, Complex.re_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
          Complex.re_ofReal_mul]
        rw [cov]; ring
      simp_rw [h1]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_cov i j).const_mul _
    have h0i : SLt (x 0) (x i) := hx 0 i (Fin.pos_of_ne_zero hi)
    have hn : ∀ j, (n j).2 < (x i).2 ∨ ((n j).2 = (x i).2 ∧ (n j).1 ≤ (x i).1) := by
      intro j
      cases j with
      | none => exact h0i.imp id fun h => ⟨h.1, h.2.le⟩
      | some j =>
        show ((if j ≤ i then x j else x i).2 < (x i).2) ∨ _
        by_cases hj : j ≤ i
        · simp only [n, Option.elim, hj, ite_true]
          rcases hj.lt_or_eq with h | h
          · exact (hx j i h).imp id fun h => ⟨h.1, h.2.le⟩
          · rw [h]; exact Or.inr ⟨rfl, le_rfl⟩
        · simp only [n, Option.elim, hj, ite_false]
          exact Or.inr ⟨trivial, le_rfl⟩
    have h2 := jensen_two n a (x i) hn hint
    have hlead : ∑ j with n j = x i, a j = 1 := by
      rw [Finset.sum_filter, Fintype.sum_option]
      have e1 : (if n none = x i then a none else 0) = 0 := ite_eq_right h0i.ne
      rw [e1, zero_add, Finset.sum_eq_single i]
      · simp [n, a, hci]
      · intro j _ hj
        by_cases hji : j ≤ i
        · refine ite_eq_right ?_
          show ¬ (if j ≤ i then x j else x i) = x i
          rw [ite_eq_left hji]
          exact (hx j i (lt_of_le_of_ne hji hj)).ne
        · have : a (some j) = 0 := by
            show ((c j : ℝ) : ℂ) = 0
            rw [hc j (not_le.mp hji), Complex.ofReal_zero]
          rw [this, ite_self]
      · simp
    rw [hlead, norm_one, one_pow, one_mul] at h2
    simp_rw [hsum] at h2
    nlinarith [sq_nonneg (∑ i, c i)]

lemma covMat_symm : (covMat x)ᵀ = covMat x := by
  ext i j
  simp only [Matrix.transpose_apply, covMat]
  simp_rw [cov_comm j i]

lemma covMat_posDef (hx : ∀ i j, i < j → SLt (x i) (x j)) : (covMat x).PosDef := by
  classical
  refine posDef_of covMat_symm fun c hc => ?_
  have hne : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun i => i) hne
  have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
  have h1 := covMat_chain hx i ((c i)⁻¹ • c) (by simp [hci]) (by
    intro j hj
    have : c j = 0 := by
      by_contra h
      exact absurd (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (not_le.mpr hj)
    simp [this])
  have h2 : (0 : ℝ) < if i = 0 then 1 else exp (-hst) := by split_ifs <;> positivity
  have h3 := h2.trans_le h1
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h3
  exact pos_of_mul_pos_right h3 (mul_self_nonneg _)

lemma covMat_det (hx : ∀ i j, i < j → SLt (x i) (x j)) :
    exp (-hst * m) ≤ (covMat x).det := by
  have h := prod_le_det (m + 1) (covMat x) (fun i => if i = 0 then 1 else exp (-hst))
    (covMat_posDef hx) (fun i => by split_ifs <;> positivity) (covMat_chain hx)
  rw [Fin.prod_univ_succ] at h
  simp only [Fin.succ_ne_zero, ite_true, ite_false, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  rwa [← exp_nat_mul, mul_comm] at h

/-! ### The graph -/

/-- The graph of `C` on the index set of the enumeration. -/
def enumG (x : Fin (m + 1) → Site) : SimpleGraph (Fin (m + 1)) :=
  ⟨fun i j => Nbr (x i) (x j), ⟨fun _ _ h => h.symm⟩, ⟨fun _ => not_nbr_self _⟩⟩

lemma enumG_eq (hinj : Function.Injective x) {C : Finset Site} (hC : ∀ y, y ∈ C ↔ ∃ i, x i = y) :
    enumG x = (gr ↑C).comap (⟨x, hinj⟩ : Fin (m + 1) ↪ Site) := by
  ext i j
  exact ⟨fun h => ⟨(hC _).mpr ⟨i, rfl⟩, (hC _).mpr ⟨j, rfl⟩, h⟩, fun h => h.2.2⟩

lemma enumG_tau (hinj : Function.Injective x) {C : Finset Site} (hC : ∀ y, y ∈ C ↔ ∃ i, x i = y) :
    tau (enumG x) = tau (gr ↑C) := by
  rw [enumG_eq hinj hC]
  exact tau_comap _ fun u v h => (hC u).mp h.1

lemma enumG_connected {C : Finset Site} (hC : ∀ y, y ∈ C ↔ ∃ i, x i = y) (hconn : PConn ↑C)
    (hinj : Function.Injective x) : (enumG x).Connected := by
  refine ⟨fun i j => ?_⟩
  have h1 := hconn (x i) ((hC _).mpr ⟨i, rfl⟩) (x j) ((hC _).mpr ⟨j, rfl⟩)
  have key : ∀ y, (gr ↑C).Reachable (x i) y → ∃ j, x j = y ∧ (enumG x).Reachable i j := by
    intro y hy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact ⟨i, rfl, SimpleGraph.Reachable.refl _⟩
    | tail _ hbc ih =>
      obtain ⟨j, rfl, hj⟩ := ih
      obtain ⟨l, rfl⟩ := (hC _).mp hbc.2.1
      exact ⟨l, rfl, hj.trans (SimpleGraph.Adj.reachable (G := enumG x) hbc.2.2)⟩
  obtain ⟨l, hl, h2⟩ := key _ h1
  rwa [hinj hl] at h2

open Classical in
/-- `∑ deg + b(C) = 4 |C|`. -/
lemma sum_degree (hinj : Function.Injective x) {C : Finset Site}
    (hC : ∀ y, y ∈ C ↔ ∃ i, x i = y) :
    ∑ i, (enumG x).degree i + bd (C : Set Site) = 4 * (m + 1) := by
  have h1 : bd (C : Set Site) =
      ((Finset.univ ×ˢ dirs).filter fun p : Fin (m + 1) × Site => x p.1 + p.2 ∉ C).card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective (f := fun p : Fin (m + 1) × Site =>
      (x p.1, p.2)) _ (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (hinj h.1) h.2), bd]
    congr 1
    ext ⟨y, d⟩
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hd, hy, hyd⟩
      obtain ⟨i, rfl⟩ := (hC _).mp (Finset.mem_coe.mp hy)
      exact ⟨(i, d), ⟨mem_dirs.mpr hd, hyd⟩, rfl, rfl⟩
    · rintro ⟨⟨i, d⟩, ⟨hd, h⟩, rfl, rfl⟩
      exact ⟨mem_dirs.mp hd, Finset.mem_coe.mpr ((hC _).mpr ⟨i, rfl⟩), h⟩
  have h2 : ∑ i, (enumG x).degree i =
      ((Finset.univ ×ˢ dirs).filter fun p : Fin (m + 1) × Site => x p.1 + p.2 ∈ C).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => x j - x i) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      obtain ⟨d, hd, h⟩ := nbr_iff_dir.mp hj
      rw [Finset.mem_filter, h, add_sub_cancel_left, ← h]
      exact ⟨mem_dirs.mpr hd, (hC _).mpr ⟨j, rfl⟩⟩
    · intro j _ l _ h
      exact hinj (sub_left_injective h)
    · intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨j, hj⟩ := (hC _).mp hd.2
      refine ⟨j, ?_, by rw [hj, add_sub_cancel_left]⟩
      rw [SimpleGraph.mem_neighborFinset]
      show Nbr (x i) (x j)
      rw [hj]
      exact (mem_dirs.mp hd.1).nbr _
  rw [h1, h2, Finset.card_filter_add_card_filter_not, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]
  have : dirs.card = 4 := by decide
  rw [this, mul_comm]

open Classical in
/-- The mean energy: `tr ((Δ + e_o e_oᵀ) S) = 1 + ∑ deg / 4`. -/
lemma trace_lapO_covMat : (lapO (enumG x) 0 * covMat x).trace =
    1 + (∑ i, (enumG x).degree i : ℕ) / 4 := by
  set S := covMat x with hS
  have hsymm : ∀ i j, S i j = S j i := fun i j => congrFun (congrFun covMat_symm j) i
  have h00 : S 0 0 = 1 := by simp [hS, covMat, cov]
  have hhalf : ∀ i j, (enumG x).Adj i j → S i i + S j j - 2 * S i j = 1 / 2 := by
    intro i j hij
    rw [← integral_nbr hij, hS]
    simp only [covMat]
    have h1 : ∀ k, ‖chS (x i) k - chS (x j) k‖ ^ 2 / sym k =
        cov x i i k / sym k + cov x j j k / sym k - 2 * (cov x i j k / sym k) := by
      intro k
      have : chS (x i) k - chS (x j) k = (chS (x i) k - chS (x 0) k) - (chS (x j) k - chS (x 0) k) := by
        ring
      rw [this, Complex.sq_norm, Complex.normSq_apply]
      simp only [cov, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im]
      ring
    simp_rw [h1]
    have i1 := integrable_cov (x := x) i i
    have i2 := integrable_cov (x := x) j j
    have i3 := (integrable_cov (x := x) i j).const_mul 2
    have e1 : ∫ k, (cov x i i k / sym k + cov x j j k / sym k - 2 * (cov x i j k / sym k)) ∂μ₂ =
        ∫ k, (cov x i i k / sym k + cov x j j k / sym k) ∂μ₂ -
          ∫ k, 2 * (cov x i j k / sym k) ∂μ₂ := integral_sub (i1.add i2) i3
    rw [e1, integral_add i1 i2, integral_const_mul]
    ring
  have h1 : (lapO (enumG x) 0 * S).trace =
      ∑ i, ∑ j, (if (enumG x).Adj i j then S i i - S i j else 0) + 1 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, lapO, Matrix.add_apply, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ((enumG x).degree i : ℝ) * S i i =
          ∑ j, if (enumG x).Adj i j then S i i else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 3
        ext j; simp
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [hsymm j i]
      · ring
    · simp [h00]
  have h2 : ∑ i, ∑ j, (if (enumG x).Adj i j then S i i - S i j else 0) =
      ∑ i, ∑ j, (if (enumG x).Adj i j then S j j - S i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]
    exact if_congr (SimpleGraph.adj_comm _ _ _) rfl rfl
  have h3 : ∑ i, ∑ j, (if (enumG x).Adj i j then S i i - S i j else 0) +
      ∑ i, ∑ j, (if (enumG x).Adj i j then S j j - S i j else 0) =
      (∑ i, (enumG x).degree i : ℕ) / 2 := by
    rw [← Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    have h4 : ∀ j, ((if (enumG x).Adj i j then S i i - S i j else 0) +
        if (enumG x).Adj i j then S j j - S i j else 0) =
        if (enumG x).Adj i j then 1 / 2 else 0 := by
      intro j
      split_ifs with h
      · rw [← hhalf i j h]; ring
      · ring
    simp_rw [h4]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have : (Finset.univ.filter fun j => (enumG x).Adj i j) = (enumG x).neighborFinset i := by
      ext j; simp
    rw [this]; ring
  rw [h1]
  linarith

end enum

/-- The left inequality of Theorem 13.1. -/
theorem log_tau_le (C : Finset Site) (hne : C.Nonempty) (hC : PConn ↑C) :
    log (tau (gr ↑C)) ≤ hst * C.card - bd (C : Set Site) / 4 - (hst - 1) := by
  classical
  obtain ⟨m, x, hm, hx, hxC⟩ := exists_enum C hne
  have hinj := enum_injective hx
  have hconn := enumG_connected hxC hC hinj
  have htau := enumG_tau hinj hxC
  have hdet := det_lapO hconn (0 : Fin (m + 1))
  have hpos : 0 < tau (enumG x) := tau_pos (Set.toFinite _)
  have hS := covMat_posDef hx
  -- the matrix of the graph is positive definite
  have hA : (lapO (enumG x) 0).PosDef := by
    have h1 : (lapO (enumG x) 0).PosSemidef := by
      refine Matrix.PosSemidef.add (SimpleGraph.posSemidef_lapMatrix ℝ (enumG x)) ?_
      refine Matrix.PosSemidef.diagonal fun i => ?_
      show (0 : ℝ) ≤ if i = 0 then 1 else 0
      split_ifs <;> norm_num
    rw [Matrix.PosSemidef.posDef_iff_isUnit h1, Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos.ne')
  have h1 := log_det_add_log_det_le hA hS
  rw [hdet, trace_lapO_covMat, Fintype.card_fin, htau] at h1
  have h2 : -hst * m ≤ log (covMat x).det := by
    have := log_le_log (exp_pos _) (covMat_det hx)
    rwa [log_exp] at this
  have h3 : ((∑ i, (enumG x).degree i : ℕ) : ℝ) + bd (C : Set Site) = 4 * (m + 1) := by
    have := sum_degree hinj hxC
    exact_mod_cast this
  rw [hm]
  push_cast at h1 h3 ⊢
  linarith

end LJ.Low
