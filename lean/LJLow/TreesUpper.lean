import LJLow.TreesLower

/-!
# Theorem 13.1, the right inequality

`𝔥 |C| - log τ(C) ≤ b(C) log 4` for a finite connected set `C`.

* `hst_le_log_det`: `log det Δ_C ≥ 𝔥 |C|` (Jensen's inequality for the spectral measures);
* `det_dirM_le`: `det Δ_C ≤ 4 ^ (b - 1) τ(C)` if `C` has no holes; the edges to the ground are added in
  the cyclic order of the boundary, here as rank one updates of the matrix;
* `log_tau_ge`: the general case, by filling one hole after the other with Lemma 13.2.
-/

namespace LJ.Low

open MeasureTheory Real Set Matrix

section enum

variable {m : ℕ} {x : Fin (m + 1) → Site}

open Classical in
/-- The Laplacian of `ℤ²`, compressed to `C`. -/
noncomputable def dirM (x : Fin (m + 1) → Site) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => (if i = j then 4 else 0) - if Nbr (x i) (x j) then 1 else 0

/-- `Re (e_x e_y^*)`. -/
noncomputable def rr (x : Fin (m + 1) → Site) (i j : Fin (m + 1)) (k : ℝ × ℝ) : ℝ :=
  (chS (x i) k * (starRingEnd ℂ) (chS (x j) k)).re

lemma conj_ch (n : ℤ) (θ : ℝ) : (starRingEnd ℂ) (ch n θ) = ch (-n) θ := by
  rw [ch, ch, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma conj_chS (y : Site) (k : ℝ × ℝ) : (starRingEnd ℂ) (chS y k) = chS (-y) k := by
  rw [chS, chS, map_mul, conj_ch, conj_ch]; rfl

lemma rr_eq (i j : Fin (m + 1)) (k : ℝ × ℝ) : rr x i j k = (chS (x i - x j) k).re := by
  rw [rr, conj_chS, ← chS_add, sub_eq_add_neg]

lemma rr_self (i : Fin (m + 1)) (k : ℝ × ℝ) : rr x i i k = 1 := by
  rw [rr_eq, sub_self, chS_zero, Complex.one_re]

lemma continuous_rr (i j : Fin (m + 1)) : Continuous (rr x i j) := by
  simp_rw [funext fun k => rr_eq (x := x) i j k]
  exact Complex.continuous_re.comp (continuous_chS _)

lemma abs_rr_le (i j : Fin (m + 1)) (k : ℝ × ℝ) : |rr x i j k| ≤ 1 := by
  rw [rr_eq]
  exact (Complex.abs_re_le_norm _).trans (norm_chS _ _).le

lemma integrable_rr_mul {f : ℝ × ℝ → ℝ} (hf : Integrable f μ₂) (i j : Fin (m + 1)) :
    Integrable (fun k => rr x i j k * f k) μ₂ :=
  hf.bdd_mul (c := 1) (continuous_rr i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => by rw [Real.norm_eq_abs]; exact abs_rr_le i j k)

lemma integral_re_chS (y : Site) : ∫ k, (chS y k).re ∂μ₂ = if y = 0 then 1 else 0 := by
  have h1 : Integrable (chS y) μ₂ := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_chS y).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun k => (norm_chS y k).le
  have h2 := integral_re h1
  simp only [RCLike.re_eq_complex_re] at h2
  rw [h2, integral_chS]
  split_ifs <;> simp

lemma integral_rr (hinj : Function.Injective x) (i j : Fin (m + 1)) :
    ∫ k, rr x i j k ∂μ₂ = if i = j then 1 else 0 := by
  simp_rw [rr_eq]
  rw [integral_re_chS]
  refine if_congr ?_ rfl rfl
  rw [sub_eq_zero]
  exact hinj.eq_iff

lemma sym_eq_sum (k : ℝ × ℝ) : (sym k : ℂ) = 4 - ∑ d ∈ dirs, chS d k := by
  have h1 : ∀ θ : ℝ, ch 1 θ + ch (-1) θ = ((2 * cos θ : ℝ) : ℂ) := by
    intro θ
    rw [ch, ch]
    push_cast
    rw [Complex.cos]
    simp
    ring
  have h2 : ∑ d ∈ dirs, chS d k = chS (1, 0) k + (chS (0, 1) k + (chS (-1, 0) k + chS (0, -1) k)) := by
    rw [dirs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [h2]
  simp only [chS, ch_zero, mul_one, one_mul]
  have e1 := h1 k.1
  have e2 := h1 k.2
  rw [sym]
  push_cast at e1 e2 ⊢
  linear_combination e1 + e2

lemma integral_rr_sym (hinj : Function.Injective x) (i j : Fin (m + 1)) :
    ∫ k, rr x i j k * sym k ∂μ₂ = dirM x i j := by
  have h1 : ∀ k, rr x i j k * sym k =
      4 * (chS (x i - x j) k).re - ∑ d ∈ dirs, (chS (x i - x j + d) k).re := by
    intro k
    rw [rr_eq, ← Complex.re_mul_ofReal, sym_eq_sum, mul_sub, Complex.sub_re, Finset.mul_sum,
      Complex.re_sum, mul_comm _ (4 : ℂ)]
    simp_rw [chS_add]
    congr 1
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hint : ∀ y, Integrable (fun k => (chS y k).re) μ₂ := by
    intro y
    refine (integrable_const (1 : ℝ)).mono'
      (Complex.continuous_re.comp (continuous_chS y)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun k =>
      (Complex.abs_re_le_norm _).trans (norm_chS y k).le
  simp_rw [h1]
  rw [integral_sub ((hint _).const_mul 4) (integrable_finsetSum _ fun d _ => hint _),
    integral_const_mul, integral_finsetSum _ fun d _ => hint _]
  simp_rw [integral_re_chS]
  rw [dirM]
  congr 1
  · rw [mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    rw [sub_eq_zero]; exact hinj.eq_iff
  · by_cases h : Nbr (x i) (x j)
    · obtain ⟨d, hd, h2⟩ := nbr_iff_dir.mp h
      rw [ite_eq_left h, Finset.sum_eq_single d]
      · rw [h2]; simp
      · intro d' _ hd'
        refine ite_eq_right fun h3 => hd' ?_
        rw [h2] at h3
        have : d' = d := by
          have h4 : x i - (x i + d) + d' = d' - d := by abel
          rw [h4, sub_eq_zero] at h3
          exact h3
        exact this
      · exact fun h => absurd (mem_dirs.mpr hd) h
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun d hd => ite_eq_right fun h3 => h ?_
      have : x j = x i + d := by
        have h4 : x i - x j + d = (x i + d) - x j := by abel
        rw [h4, sub_eq_zero] at h3
        exact h3.symm
      rw [this]; exact (mem_dirs.mp hd).nbr _

/-- (13.4): `log det Δ_C ≥ 𝔥 |C|`. -/
theorem hst_le_log_det (hinj : Function.Injective x) (hM : (dirM x).PosDef) :
    hst * (m + 1) ≤ log (dirM x).det := by
  classical
  have hH := hM.isHermitian
  have hpos : ∀ l, 0 < hH.eigenvalues l := hM.eigenvalues_pos
  set U := (↑hH.eigenvectorUnitary : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) with hU
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  have hlam : ∀ l, hH.eigenvalues l = ∑ i, ∑ j, U i l * U j l * dirM x i j := by
    intro l
    rw [hH.eigenvalues_eq]
    simp only [star_trivial, RCLike.re_to_real, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hU, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
    ring
  let f : Fin (m + 1) → ℝ × ℝ → ℝ := fun l k => ∑ i, ∑ j, U i l * U j l * rr x i j k
  have hfnn : ∀ l k, 0 ≤ f l k := by
    intro l k
    have : f l k = ‖∑ i, (U i l : ℂ) * chS (x i) k‖ ^ 2 := by
      rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum,
        Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, rr]
    rw [this]; positivity
  have hfg : ∀ (g : ℝ × ℝ → ℝ), Integrable g μ₂ → ∀ l, Integrable (fun k => f l k * g k) μ₂ ∧
      ∫ k, f l k * g k ∂μ₂ = ∑ i, ∑ j, U i l * U j l * ∫ k, rr x i j k * g k ∂μ₂ := by
    intro g hg l
    have e1 : ∀ k, f l k * g k = ∑ i, ∑ j, U i l * U j l * (rr x i j k * g k) := by
      intro k
      simp only [f, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_rr_mul hg i j).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_rr_mul hg i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_rr_mul hg i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hsym : Integrable sym μ₂ := by
    refine (integrable_const (8 : ℝ)).mono' continuous_sym.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sym_nonneg k)]; exact sym_le k
  have hf1 : ∀ l, ∫ k, f l k * 1 ∂μ₂ = 1 := by
    intro l
    rw [(hfg (fun _ => 1) (integrable_const _) l).2]
    simp_rw [mul_one, integral_rr hinj]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have := congrFun (congrFun hUU' l) l
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have hf2 : ∀ l, ∫ k, f l k * sym k ∂μ₂ = hH.eigenvalues l := by
    intro l
    rw [(hfg sym hsym l).2, hlam]
    simp_rw [integral_rr_sym hinj]
  -- the tangent line inequality for each eigenvalue
  have hf3 : ∀ l, ∫ k, f l k * log (sym k) ∂μ₂ ≤ log (hH.eigenvalues l) := by
    intro l
    have i1 := (hfg _ integrable_log_sym l).1
    have i2 := (hfg (fun _ => 1) (integrable_const _) l).1
    have i3 := (hfg sym hsym l).1
    have h1 : ∫ k, f l k * log (sym k) ∂μ₂ ≤ ∫ k, ((log (hH.eigenvalues l) - 1) * (f l k * 1) +
        (hH.eigenvalues l)⁻¹ * (f l k * sym k)) ∂μ₂ := by
      refine integral_mono_ae i1 ((i2.const_mul _).add (i3.const_mul _)) ?_
      filter_upwards [ae_sym_pos] with k hk
      have h2 := log_le_sub_one_of_pos (div_pos hk (hpos l))
      rw [log_div hk.ne' (hpos l).ne'] at h2
      have h3 : log (sym k) ≤ log (hH.eigenvalues l) - 1 + (hH.eigenvalues l)⁻¹ * sym k := by
        rw [div_eq_inv_mul] at h2; linarith
      calc f l k * log (sym k) ≤ f l k * (log (hH.eigenvalues l) - 1 +
            (hH.eigenvalues l)⁻¹ * sym k) := mul_le_mul_of_nonneg_left h3 (hfnn l k)
        _ = _ := by ring
    rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
      hf1, hf2, inv_mul_cancel₀ (hpos l).ne'] at h1
    linarith
  have hsum : ∀ k, ∑ l, f l k = m + 1 := by
    intro k
    simp only [f]
    rw [Finset.sum_comm]
    have h1 : ∀ i, ∑ l, ∑ j, U i l * U j l * rr x i j k = 1 := by
      intro i
      rw [Finset.sum_comm]
      have h2 : ∀ j, ∑ l, U i l * U j l * rr x i j k = (if i = j then 1 else 0) * rr x i j k := by
        intro j
        rw [← Finset.sum_mul]
        congr 1
        have := congrFun (congrFun hUU i) j
        rwa [Matrix.mul_apply, Matrix.one_apply] at this
      simp_rw [h2]
      simp [rr_self]
    simp_rw [h1]
    simp
  have hdet : log (dirM x).det = ∑ l, log (hH.eigenvalues l) := by
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact log_prod fun l _ => (hpos l).ne'
  rw [hdet]
  calc hst * (m + 1) = ∫ k, (∑ l, f l k) * log (sym k) ∂μ₂ := by
        simp_rw [hsum]
        rw [integral_const_mul, hst, mul_comm]
    _ = ∑ l, ∫ k, f l k * log (sym k) ∂μ₂ := by
        simp_rw [Finset.sum_mul]
        exact integral_finsetSum _ fun l _ => (hfg _ integrable_log_sym l).1
    _ ≤ _ := Finset.sum_le_sum fun l _ => hf3 l

/-! ### The edges to the ground -/

open Classical in
/-- Quadratic form of the Laplacian of the graph. -/
lemma lap_quad (f : Fin (m + 1) → ℝ) : f ⬝ᵥ (enumG x).lapMatrix ℝ *ᵥ f =
    (∑ i, ∑ j, if Nbr (x i) (x j) then (f i - f j) ^ 2 else 0) / 2 := by
  have := SimpleGraph.lapMatrix_toLinearMap₂' ℝ (enumG x) f
  rw [Matrix.toLinearMap₂'_apply'] at this
  exact this

open Classical in
lemma lap_quad_ge_two {a b c : Fin (m + 1)} (hab : Nbr (x a) (x b)) (hbc : Nbr (x b) (x c))
    (hac : a ≠ c) (f : Fin (m + 1) → ℝ) :
    (f a - f b) ^ 2 + (f b - f c) ^ 2 ≤ f ⬝ᵥ (enumG x).lapMatrix ℝ *ᵥ f := by
  have hab' : a ≠ b := fun h => not_nbr_self _ (h ▸ hab)
  have hbc' : b ≠ c := fun h => not_nbr_self _ (h ▸ hbc)
  rw [lap_quad, ← Finset.sum_product']
  have h1 : ∑ p ∈ ({(a, b), (b, a), (b, c), (c, b)} : Finset (Fin (m + 1) × Fin (m + 1))),
      (if Nbr (x p.1) (x p.2) then (f p.1 - f p.2) ^ 2 else 0) ≤
      ∑ p ∈ Finset.univ ×ˢ Finset.univ,
        (if Nbr (x p.1) (x p.2) then (f p.1 - f p.2) ^ 2 else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => by simp) fun p _ _ => ?_
    split_ifs <;> positivity
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at h1
  · simp only [hab, hab.symm, hbc, hbc.symm, ite_true] at h1
    linarith [sq_nonneg (f a - f b)]
  · simp [hbc']
  · simp [hac, hab']
  · simp [hab', hac]

open Classical in
lemma lap_quad_ge_one {a b : Fin (m + 1)} (hab : Nbr (x a) (x b)) (f : Fin (m + 1) → ℝ) :
    (f a - f b) ^ 2 ≤ f ⬝ᵥ (enumG x).lapMatrix ℝ *ᵥ f := by
  have hab' : a ≠ b := fun h => not_nbr_self _ (h ▸ hab)
  rw [lap_quad, ← Finset.sum_product']
  have h1 : ∑ p ∈ ({(a, b), (b, a)} : Finset (Fin (m + 1) × Fin (m + 1))),
      (if Nbr (x p.1) (x p.2) then (f p.1 - f p.2) ^ 2 else 0) ≤
      ∑ p ∈ Finset.univ ×ˢ Finset.univ,
        (if Nbr (x p.1) (x p.2) then (f p.1 - f p.2) ^ 2 else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => by simp) fun p _ _ => ?_
    split_ifs <;> positivity
  rw [Finset.sum_insert, Finset.sum_singleton] at h1
  · simp only [hab, hab.symm, ite_true] at h1
    linarith [sq_nonneg (f a - f b)]
  · simp [hab']

/-- The matrix unit `e_i e_iᵀ`. -/
def unitM (i : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  vecMulVec (Pi.single i 1) (Pi.single i 1)

lemma unitM_apply (i a b : Fin (m + 1)) : unitM i a b = if a = b then (if a = i then 1 else 0) else 0 := by
  rw [unitM, vecMulVec_apply, Pi.single_apply, Pi.single_apply]
  by_cases h1 : a = b
  · subst h1; by_cases h2 : a = i <;> simp [h2]
  · rw [ite_eq_right h1]
    by_cases h2 : a = i
    · have h3 : ¬ b = i := fun h => h1 (h2.trans h.symm)
      simp [h3]
    · simp [h2]

lemma unitM_quad (i : Fin (m + 1)) (f : Fin (m + 1) → ℝ) : f ⬝ᵥ unitM i *ᵥ f = f i ^ 2 := by
  rw [unitM, vecMulVec_mulVec, dotProduct_smul, single_dotProduct, dotProduct_single]
  simp [sq]

lemma unitM_posSemidef (i : Fin (m + 1)) : (unitM i).PosSemidef := by
  have := posSemidef_vecMulVec_self_star (R := ℝ) (Pi.single i 1 : Fin (m + 1) → ℝ)
  rwa [star_trivial] at this

open Classical in
/-- The index of a site. -/
noncomputable def idx (x : Fin (m + 1) → Site) (y : Site) : Fin (m + 1) :=
  if h : ∃ i, x i = y then h.choose else 0

lemma idx_spec {y : Site} (h : ∃ i, x i = y) : x (idx x y) = y := by
  unfold idx
  rw [dite_eq_left h]
  exact h.choose_spec

open Classical in
/-- The matrices in the proof of `det_dirM_le`. -/
noncomputable def groundSeq (x : Fin (m + 1) → Site) (D : Set Site) (e : Site × Site) :
    ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  | 0 => lapO (enumG x) (idx x e.1)
  | k + 1 => groundSeq x D e k + unitM (idx x ((succB D)^[k + 1] e).1)

open Classical in
lemma groundSeq_eq (D : Set Site) (e : Site × Site) (k : ℕ) : groundSeq x D e k =
    (enumG x).lapMatrix ℝ + ∑ j ∈ Finset.range (k + 1), unitM (idx x ((succB D)^[j] e).1) := by
  induction k with
  | zero =>
    rw [groundSeq, lapO, zero_add, Finset.sum_range_one]
    congr 1
    ext a b
    rw [Matrix.diagonal_apply, unitM_apply]
    rfl
  | succ k ih => rw [groundSeq, ih, Finset.sum_range_succ _ (k + 1), add_assoc]

open Classical in
lemma groundSeq_quad (D : Set Site) (e : Site × Site) (k : ℕ) (f : Fin (m + 1) → ℝ) :
    f ⬝ᵥ (enumG x).lapMatrix ℝ *ᵥ f + f (idx x ((succB D)^[k] e).1) ^ 2 ≤
      f ⬝ᵥ groundSeq x D e k *ᵥ f := by
  rw [groundSeq_eq, Finset.sum_range_succ, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    unitM_quad]
  have : 0 ≤ f ⬝ᵥ (∑ j ∈ Finset.range k, unitM (idx x ((succB D)^[j] e).1)) *ᵥ f := by
    have h := (posSemidef_sum (Finset.range k) fun j _ =>
      unitM_posSemidef (idx x ((succB D)^[j] e).1)).dotProduct_mulVec_nonneg f
    rwa [star_trivial] at h
  linarith

open Classical in
lemma lapO_posDef (hconn : (enumG x).Connected) (o : Fin (m + 1)) : (lapO (enumG x) o).PosDef := by
  have hdet := det_lapO hconn o
  have hpos : 0 < tau (enumG x) := tau_pos (Set.toFinite _)
  have h1 : (lapO (enumG x) o).PosSemidef := by
    refine Matrix.PosSemidef.add (SimpleGraph.posSemidef_lapMatrix ℝ (enumG x)) ?_
    refine Matrix.PosSemidef.diagonal fun i => ?_
    show (0 : ℝ) ≤ if i = o then 1 else 0
    split_ifs <;> norm_num
  rw [Matrix.PosSemidef.posDef_iff_isUnit h1, Matrix.isUnit_iff_isUnit_det, hdet]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos.ne')

lemma groundSeq_posDef (hconn : (enumG x).Connected) (D : Set Site) (e : Site × Site) (k : ℕ) :
    (groundSeq x D e k).PosDef := by
  induction k with
  | zero => exact lapO_posDef hconn _
  | succ k ih => exact ih.add_posSemidef (unitM_posSemidef _)

open Classical in
/-- Adding one edge to the ground multiplies the determinant by at most `4`. -/
lemma groundSeq_det_succ {C : Finset Site} (hC : ∀ y, y ∈ C ↔ ∃ i, x i = y)
    (hconn : (enumG x).Connected) {e : Site × Site} (he : e ∈ bondsOf (C : Set Site)) (k : ℕ) :
    (groundSeq x C e (k + 1)).det ≤ 4 * (groundSeq x C e k).det := by
  have h4 : (4 : ℝ) = 1 + 3 := by norm_num
  rw [h4]
  refine det_add_vecMulVec_le (groundSeq_posDef hconn _ e k) _ (by norm_num) fun f => ?_
  rw [single_dotProduct, one_mul, Function.iterate_succ_apply']
  have hq := groundSeq_quad (x := x) (C : Set Site) e k f
  have hl0 : 0 ≤ f ⬝ᵥ (enumG x).lapMatrix ℝ *ᵥ f := by
    rw [lap_quad]
    refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by norm_num)
    split_ifs <;> positivity
  have hm := iterate_mem he k
  set g := (succB (C : Set Site))^[k] e with hg
  obtain ⟨y, d⟩ := g
  obtain ⟨hd, hy, hy'⟩ := hm
  simp only at hd hy hy' hq
  have hyi := idx_spec ((hC y).mp hy)
  rcases succB_cases (C : Set Site) y d with ⟨h, h5⟩ | ⟨h, h', h5⟩ | ⟨h, h', h5⟩ <;> rw [h5]
  · show f (idx x y) ^ 2 ≤ _
    linarith [sq_nonneg (f (idx x y))]
  · show f (idx x (y + rot d)) ^ 2 ≤ _
    have hzi := idx_spec ((hC _).mp h)
    have h6 := lap_quad_ge_one (x := x) (a := idx x (y + rot d)) (b := idx x y)
      (by rw [hyi, hzi]; exact (hd.rot.nbr y).symm) f
    nlinarith [sq_nonneg (f (idx x (y + rot d)) - f (idx x y) - f (idx x y)),
      sq_nonneg (f (idx x (y + rot d)) - f (idx x y)), sq_nonneg (f (idx x y))]
  · show f (idx x (y + d + rot d)) ^ 2 ≤ _
    have hzi := idx_spec ((hC _).mp h)
    have hwi := idx_spec ((hC _).mp h')
    have hne : idx x (y + d + rot d) ≠ idx x y := by
      intro h7
      have := congrArg x h7
      rw [hyi, hwi] at this
      rcases hd with rfl | rfl | rfl | rfl <;> simp [rot, Prod.ext_iff] at this
    have h6 := lap_quad_ge_two (x := x) (a := idx x (y + d + rot d)) (b := idx x (y + rot d))
      (c := idx x y) (by rw [hzi, hwi, add_right_comm]; exact (hd.nbr _).symm)
      (by rw [hyi, hzi]; exact (hd.rot.nbr y).symm) hne f
    set p := f (idx x (y + d + rot d)) with hp
    set q := f (idx x (y + rot d)) with hq'
    set r := f (idx x y) with hr
    have h8 : p ^ 2 ≤ 3 * ((p - q) ^ 2 + (q - r) ^ 2 + r ^ 2) := by
      nlinarith [sq_nonneg ((p - q) - (q - r)), sq_nonneg ((q - r) - r), sq_nonneg ((p - q) - r)]
    linarith

open Classical in
/-- `det Δ_C ≤ 4 ^ (b - 1) τ(C)` if `C` has no holes. -/
theorem det_dirM_le (hinj : Function.Injective x) {C : Finset Site}
    (hC : ∀ y, y ∈ C ↔ ∃ i, x i = y) (hconn : PConn ↑C) (hH : SConn (C : Set Site)ᶜ) :
    (dirM x).PosDef ∧ (dirM x).det ≤ 4 ^ (bd (C : Set Site) - 1) * tau (gr ↑C) := by
  have hne : (C : Set Site).Nonempty := ⟨x 0, (hC _).mpr ⟨0, rfl⟩⟩
  have hfin : (bondsOf (C : Set Site)).Finite := bondsOf_finite C.finite_toSet
  have hb4 := four_le_bd C.finite_toSet hne
  obtain ⟨e, he⟩ : (bondsOf (C : Set Site)).Nonempty := by
    rw [← Set.ncard_pos hfin]
    have : bd (C : Set Site) = (bondsOf (C : Set Site)).ncard := rfl
    omega
  have hG := enumG_connected hC hconn hinj
  set b := bd (C : Set Site) with hbdef
  -- the bonds are enumerated without repetitions
  have himg : (Finset.range b).image (fun j => (succB (C : Set Site))^[j] e) = hfin.toFinset := by
    ext f
    rw [Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨j, _, rfl⟩; exact iterate_mem he j
    · intro hf
      obtain ⟨j, hj, h⟩ := bonds_cycle hconn hH hfin he f hf
      exact ⟨j, Finset.mem_range.mpr hj, h⟩
  have hinjb : Set.InjOn (fun j => (succB (C : Set Site))^[j] e) (Finset.range b) := by
    rw [← Finset.card_image_iff, himg, Finset.card_range, hbdef, bd,
      Set.ncard_eq_toFinset_card _ hfin]
  have hlast : groundSeq x C e (b - 1) = dirM x := by
    rw [groundSeq_eq, show b - 1 + 1 = b by omega,
      ← Finset.sum_image (f := fun f : Site × Site => unitM (idx x f.1)) hinjb, himg]
    ext i j
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp_rw [unitM_apply]
    have hadj : (enumG x).Adj i j ↔ Nbr (x i) (x j) := Iff.rfl
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have h1 : (∑ f ∈ hfin.toFinset, if i = idx x f.1 then (1 : ℝ) else 0) =
          ((dirs.filter fun d => x i + d ∉ C).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 1
        symm
        refine Finset.card_bij (fun d _ => (x i, d)) ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter] at hd
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          have hxi : x i ∈ C := (hC _).mpr ⟨i, rfl⟩
          refine ⟨⟨mem_dirs.mp hd.1, hxi, hd.2⟩, ?_⟩
          exact hinj (idx_spec ⟨i, rfl⟩).symm
        · intro d _ d' _ h; exact (Prod.mk.inj h).2
        · rintro ⟨y, d⟩ hf
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf
          obtain ⟨⟨hd, hy, hyd⟩, h⟩ := hf
          have hyx : x i = y := by
            rw [h]; exact idx_spec ((hC _).mp hy)
          subst hyx
          exact ⟨d, Finset.mem_filter.mpr ⟨mem_dirs.mpr hd, hyd⟩, rfl⟩
      have h2 : (enumG x).degree i = (dirs.filter fun d => x i + d ∈ C).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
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
      have h3 : (dirs.filter fun d => x i + d ∈ C).card +
          (dirs.filter fun d => x i + d ∉ C).card = 4 := by
        rw [Finset.card_filter_add_card_filter_not]; decide
      rw [h1, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, h2, dirM, ite_eq_left rfl,
        ite_eq_right (not_nbr_self _), ite_eq_right (fun h => not_nbr_self _ (hadj.mp h))]
      have : ((dirs.filter fun d => x i + d ∈ C).card : ℝ) +
          (dirs.filter fun d => x i + d ∉ C).card = 4 := by exact_mod_cast h3
      linarith
    · simp only [hij, ite_false, Finset.sum_const_zero, add_zero, dirM]
      rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply]
      rfl
  have hdet : ∀ k, (groundSeq x C e k).det ≤ 4 ^ k * tau (gr ↑C) := by
    intro k
    induction k with
    | zero =>
      rw [groundSeq, det_lapO hG, enumG_tau hinj hC, pow_zero, one_mul]
    | succ k ih =>
      calc _ ≤ _ := groundSeq_det_succ hC hG he k
        _ ≤ 4 * (4 ^ k * tau (gr ↑C)) := by gcongr
        _ = _ := by ring
  rw [← hlast]
  exact ⟨groundSeq_posDef hG _ _ _, hdet _⟩

end enum

/-- Step 1: sets without holes. -/
lemma log_tau_ge_of_sconn (C : Finset Site) (hne : C.Nonempty) (hC : PConn ↑C)
    (hH : SConn (C : Set Site)ᶜ) :
    hst * C.card - bd (C : Set Site) * log 4 ≤ log (tau (gr ↑C)) := by
  obtain ⟨m, x, hm, hx, hxC⟩ := exists_enum C hne
  have hinj := enum_injective hx
  obtain ⟨h1, h2⟩ := det_dirM_le hinj hxC hC hH
  have h3 := hst_le_log_det hinj h1
  have hpos : 0 < tau (gr ↑C) := tau_pos (gr_edgeSet_finite C.finite_toSet)
  have hpos' : (0 : ℝ) < tau (gr ↑C) := Nat.cast_pos.mpr hpos
  have h4 := log_le_log h1.det_pos h2
  rw [log_mul (by positivity) hpos'.ne', log_pow] at h4
  have h5 : ((bd (C : Set Site) - 1 : ℕ) : ℝ) ≤ bd (C : Set Site) := by
    exact_mod_cast Nat.sub_le _ _
  have h6 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  rw [hm]; push_cast
  linarith

/-- `τ(A) ≤ e^{𝔥|A|}` for every finite set. -/
lemma log_tau_le_card (A : Finset Site) : log (tau (gr ↑A)) ≤ hst * A.card := by
  classical
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    rcases A.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · have : gr ((∅ : Finset Site) : Set Site) = ⊥ := by
        ext x y
        exact ⟨fun h => absurd h.1 (by simp), fun h => h.elim⟩
      rw [this]; simp
    · set P := A.filter fun y => y ∈ pcomp (A : Set Site) q with hP
      set R := A \ P with hR
      have hPA : P ⊆ A := Finset.filter_subset _ _
      have hPc : (P : Set Site) = pcomp (A : Set Site) q := by
        ext y
        rw [Finset.mem_coe, hP, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have hqP : q ∈ P := by
        rw [← Finset.mem_coe, hPc]; exact self_mem_compOf hq
      have hPconn : PConn (P : Set Site) := by rw [hPc]; exact pcomp_pconn _ _
      have hcard : P.card + R.card = A.card := by
        rw [hR, Finset.card_sdiff_of_subset hPA]
        have := Finset.card_le_card hPA
        omega
      have hgr : gr (A : Set Site) = gr (P : Set Site) ⊔ gr (R : Set Site) := by
        ext y z
        constructor
        · intro h
          have hiff : y ∈ P ↔ z ∈ P := by
            rw [← Finset.mem_coe, ← Finset.mem_coe, hPc]
            exact ⟨fun h1 => compOf_adj h1 h.2.1 h.2.2, fun h1 => compOf_adj h1 h.1 h.2.2.symm⟩
          by_cases hy : y ∈ P
          · exact Or.inl ⟨hy, hiff.mp hy, h.2.2⟩
          · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨h.1, hy⟩,
              Finset.mem_sdiff.mpr ⟨h.2.1, fun h1 => hy (hiff.mpr h1)⟩, h.2.2⟩
        · rintro (h | h)
          · exact ⟨hPA h.1, hPA h.2.1, h.2.2⟩
          · exact ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2.1).1, h.2.2⟩
      have h1 : tau (gr (A : Set Site)) ≤ tau (gr (P : Set Site)) * tau (gr (R : Set Site)) := by
        rw [hgr]
        exact tau_sup_le_mul (gr_edgeSet_finite P.finite_toSet) (gr_edgeSet_finite R.finite_toSet)
          fun u v w h h' => (Finset.mem_sdiff.mp h'.1).2 h.1
      have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨q, hqP⟩
      have h2 := ih R.card (by omega) R rfl
      have h3 := log_tau_le P ⟨q, hqP⟩ hPconn
      have h4 : (4 : ℝ) ≤ bd (P : Set Site) := by
        exact_mod_cast four_le_bd P.finite_toSet ⟨q, hqP⟩
      have p1 : (0 : ℝ) < tau (gr (A : Set Site)) :=
        Nat.cast_pos.mpr (tau_pos (gr_edgeSet_finite A.finite_toSet))
      have p2 : (0 : ℝ) < tau (gr (P : Set Site)) :=
        Nat.cast_pos.mpr (tau_pos (gr_edgeSet_finite P.finite_toSet))
      have p3 : (0 : ℝ) < tau (gr (R : Set Site)) :=
        Nat.cast_pos.mpr (tau_pos (gr_edgeSet_finite R.finite_toSet))
      have h5 : log (tau (gr (A : Set Site))) ≤
          log (tau (gr (P : Set Site))) + log (tau (gr (R : Set Site))) := by
        rw [← log_mul p2.ne' p3.ne']
        exact log_le_log p1 (by exact_mod_cast h1)
      have h6 : (P.card : ℝ) + R.card = A.card := by exact_mod_cast hcard
      rw [← h6, mul_add]
      linarith [hst_nonneg]

/-- (13.5): filling a hole. -/
lemma tau_fill {C : Finset Site} (hne : C.Nonempty) (hC : PConn (C : Set Site)) {q : Site}
    (hq : q ∉ C) (hH : (scomp (C : Set Site)ᶜ q).Finite) :
    log (tau (gr ((C : Set Site) ∪ scomp (C : Set Site)ᶜ q))) ≤
      bd (scomp (C : Set Site)ᶜ q) * log 4 + hst * (scomp (C : Set Site)ᶜ q).ncard +
        log (tau (gr ↑C)) := by
  set H := scomp (C : Set Site)ᶜ q with hHdef
  have hqH : q ∈ H := self_mem_compOf hq
  have hb4 := four_le_bd hH ⟨q, hqH⟩
  have h1 := tau_glue (D := Hᶜ) (C₀ := C) (K := H) (pconn_compl_scomp hC hne q)
    (by rw [compl_compl]; exact scomp_sconn _ _) (by
      rw [← Set.ncard_pos (by rw [bondsOf_compl]; exact (bondsOf_finite hH).image _)]
      have := bd_compl H
      have h2 : bd Hᶜ = (bondsOf Hᶜ).ncard := rfl
      omega) (fun y hy h => h.1 hy) (by rw [compl_compl]) C.finite_toSet hH
    (by
      rintro y ⟨hy, z, hz, hyz⟩
      rw [Set.mem_compl_iff, not_not] at hz
      exact mem_of_star_scomp hy hz hyz)
    (by
      rintro y ⟨hy, _⟩
      rwa [compl_compl] at hy)
  rw [bd_compl] at h1
  have h2 := log_tau_le_card hH.toFinset
  rw [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card _ hH] at h2
  have p1 : (0 : ℝ) < tau (gr ((C : Set Site) ∪ H)) :=
    Nat.cast_pos.mpr (tau_pos (gr_edgeSet_finite (C.finite_toSet.union hH)))
  have p2 : (0 : ℝ) < tau (gr (C : Set Site)) :=
    Nat.cast_pos.mpr (tau_pos (gr_edgeSet_finite C.finite_toSet))
  have p3 : (0 : ℝ) < tau (gr H) := Nat.cast_pos.mpr (tau_pos (gr_edgeSet_finite hH))
  have h3 : (tau (gr ((C : Set Site) ∪ H)) : ℝ) ≤
      4 ^ (bd H - 1) * (tau (gr (C : Set Site)) * tau (gr H)) := by exact_mod_cast h1
  have h4 := log_le_log p1 h3
  rw [log_mul (by positivity) (by positivity), log_mul p2.ne' p3.ne', log_pow] at h4
  have h5 : ((bd H - 1 : ℕ) : ℝ) ≤ bd H := by exact_mod_cast Nat.sub_le _ _
  have h6 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  linarith

/-- The right inequality of Theorem 13.1. -/
theorem log_tau_ge (C : Finset Site) (hne : C.Nonempty) (hC : PConn ↑C) :
    hst * C.card - bd (C : Set Site) * log 4 ≤ log (tau (gr ↑C)) := by
  classical
  induction hn : bd (C : Set Site) using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst hn
    by_cases hH : SConn (C : Set Site)ᶜ
    · exact log_tau_ge_of_sconn C hne hC hH
    · obtain ⟨q, hq, hfin⟩ := exists_finite_scomp C.finite_toSet hH
      set H := scomp (C : Set Site)ᶜ q with hHdef
      have hqH : q ∈ H := self_mem_compOf hq
      have hb4 := four_le_bd hfin ⟨q, hqH⟩
      have hbd : bd (C : Set Site) = bd ((C : Set Site) ∪ H) + bd H :=
        bd_fill C.finite_toSet q hfin
      have hcoe : ((C ∪ hfin.toFinset : Finset Site) : Set Site) = (C : Set Site) ∪ H := by
        rw [Finset.coe_union, Set.Finite.coe_toFinset]
      have hdisj : Disjoint C hfin.toFinset := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        rw [Set.Finite.mem_toFinset] at hy'
        exact hy'.1 hy
      have h1 := ih (bd ((C : Set Site) ∪ H)) (by omega) (C ∪ hfin.toFinset)
        (hne.mono Finset.subset_union_left) (by rw [hcoe]; exact pconn_fill hC hne q) (by rw [hcoe])
      have h2 := tau_fill hne hC hq hfin
      rw [hcoe, Finset.card_union_of_disjoint hdisj, ← Set.ncard_eq_toFinset_card _ hfin] at h1
      have h3 : (bd (C : Set Site) : ℝ) = bd ((C : Set Site) ∪ H) + bd H := by exact_mod_cast hbd
      rw [h3]
      push_cast at h1
      linarith

/-- **Theorem 13.1.** -/
theorem trees (C : Finset Site) (hne : C.Nonempty) (hC : PConn ↑C) :
    bd (C : Set Site) / 4 + hst - 1 ≤ hst * C.card - log (tau (gr ↑C)) ∧
      hst * C.card - log (tau (gr ↑C)) ≤ bd (C : Set Site) * log 4 := by
  have h1 := log_tau_le C hne hC
  have h2 := log_tau_ge C hne hC
  constructor <;> linarith

end LJ.Low
