import LJLow.Symbol
import LJLow.Linalg
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Matrices with a `2 × 2` symbol on `ℤ²`

For a symbol `D(k)`, a `2 × 2` matrix function on the torus, `kr D z = ∫ D(k) cos (z·k)` and
`tm (kr D) A` is the truncation to a finite set `A` of sites.  We prove

* `quad_tm_kr`: the quadratic form of the truncation;
* `jensen_det`: `log det (tm (kr D) A) ≥ |A| ∫ log det D`;
* `fejer`: `N⁻² ∑_{v, w ∈ B_N} F (v - w) → ∑ F`, and positivity of symbols of positive kernels.
-/

namespace LJ.Low

open MeasureTheory Real Set Matrix Filter Topology

/-! ### Cosines -/

/-- `z · k`. -/
noncomputable def dotS (z : Site) (k : ℝ × ℝ) : ℝ := z.1 * k.1 + z.2 * k.2

@[fun_prop] lemma continuous_dotS (z : Site) : Continuous (dotS z) := by unfold dotS; fun_prop

lemma dotS_neg (z : Site) (k : ℝ × ℝ) : dotS (-z) k = -dotS z k := by
  unfold dotS; push_cast [Prod.fst_neg, Prod.snd_neg]; ring

lemma dotS_add (z w : Site) (k : ℝ × ℝ) : dotS (z + w) k = dotS z k + dotS w k := by
  unfold dotS; push_cast [Prod.fst_add, Prod.snd_add]; ring

lemma dotS_sub (z w : Site) (k : ℝ × ℝ) : dotS (z - w) k = dotS z k - dotS w k := by
  rw [sub_eq_add_neg, dotS_add, dotS_neg, sub_eq_add_neg]

@[simp] lemma dotS_zero (k : ℝ × ℝ) : dotS 0 k = 0 := by simp [dotS]

lemma chS_eq (z : Site) (k : ℝ × ℝ) : chS z k = Complex.exp ((dotS z k : ℝ) * Complex.I) := by
  rw [chS, ch, ch, ← Complex.exp_add]; congr 1; unfold dotS; push_cast; ring

lemma chS_re (z : Site) (k : ℝ × ℝ) : (chS z k).re = cos (dotS z k) := by
  rw [chS_eq, Complex.exp_ofReal_mul_I_re]

lemma integrable_μ₂_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ k, |f k| ≤ C) :
    Integrable f μ₂ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall h)

lemma integrable_cosS (z : Site) : Integrable (fun k => cos (dotS z k)) μ₂ :=
  integrable_μ₂_of_continuous (by fun_prop) fun _ => abs_cos_le_one _

lemma integral_cosS (z : Site) : ∫ k, cos (dotS z k) ∂μ₂ = if z = 0 then 1 else 0 := by
  have h1 : Integrable (chS z) μ₂ := (integrable_const (1 : ℝ)).mono'
    (continuous_chS z).aestronglyMeasurable (Eventually.of_forall fun k => (norm_chS z k).le)
  have h2 := integral_re h1
  simp only [RCLike.re_eq_complex_re, chS_re] at h2
  rw [h2, integral_chS]
  split_ifs <;> simp

lemma integral_cosS_mul (z w : Site) : ∫ k, cos (dotS z k) * cos (dotS w k) ∂μ₂ =
    ((if z = w then 1 else 0) + if z = -w then 1 else 0) / 2 := by
  have h : ∀ k, cos (dotS z k) * cos (dotS w k) =
      (cos (dotS (z - w) k) + cos (dotS (z + w) k)) / 2 := fun k => by
    rw [dotS_sub, dotS_add, cos_sub, cos_add]; ring
  simp_rw [h]
  rw [integral_div, integral_add (integrable_cosS _) (integrable_cosS _), integral_cosS,
    integral_cosS]
  simp only [sub_eq_zero, ← eq_neg_iff_add_eq_zero]

/-! ### Kernels and truncations -/

/-- The kernel of a symbol. -/
noncomputable def kr (D : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : Site) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ k, D k i j * cos (dotS z k) ∂μ₂

/-- The truncation of a kernel to a finite set. -/
def tm (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (A : Finset Site) : Matrix (A × Fin 2) (A × Fin 2) ℝ :=
  fun p q => M (p.1.1 - q.1.1) p.2 q.2

/-- The matrix with the entries `δ_{ij} c_v`. -/
def rowM {A : Finset Site} (c : A → ℝ) : Matrix (Fin 2) (A × Fin 2) ℝ :=
  fun i p => if i = p.2 then c p.1 else 0

section

variable {A : Finset Site}

lemma rowM_mul (c : A → ℝ) : rowM c * (rowM c)ᵀ = (∑ v, c v ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, rowM, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : i = j
  · subst h; simp [sq]
  · simp [h]

lemma rowM_quad (c : A → ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (u : A × Fin 2 → ℝ) :
    (rowM c *ᵥ u) ⬝ᵥ D *ᵥ (rowM c *ᵥ u) =
      ∑ p, ∑ q, u p * u q * (D p.2 q.2 * (c p.1 * c q.1)) := by
  have h1 : ∀ X : Fin 2 → ℝ, (rowM c *ᵥ u) ⬝ᵥ X = ∑ p, u p * c p.1 * X p.2 := fun X => by
    simp only [dotProduct, mulVec, rowM, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 : (D *ᵥ (rowM c *ᵥ u)) p.2 = ∑ q, u q * c q.1 * D p.2 q.2 := by
    rw [mulVec, dotProduct_comm]; exact h1 _
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- `Re (φ* D φ)` for `φ = ∑ u_v e^{i v·k}`. -/
noncomputable def ffm (D : Matrix (Fin 2) (Fin 2) ℝ) (u : A × Fin 2 → ℝ) (k : ℝ × ℝ) : ℝ :=
  (rowM (fun v : A => cos (dotS v.1 k)) *ᵥ u) ⬝ᵥ D *ᵥ (rowM (fun v : A => cos (dotS v.1 k)) *ᵥ u) +
    (rowM (fun v : A => sin (dotS v.1 k)) *ᵥ u) ⬝ᵥ D *ᵥ (rowM (fun v : A => sin (dotS v.1 k)) *ᵥ u)

lemma ffm_eq (D : Matrix (Fin 2) (Fin 2) ℝ) (u : A × Fin 2 → ℝ) (k : ℝ × ℝ) :
    ffm D u k = ∑ p, ∑ q, u p * u q * (D p.2 q.2 * cos (dotS (p.1.1 - q.1.1) k)) := by
  unfold ffm
  rw [rowM_quad, rowM_quad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [dotS_sub, cos_sub]; ring

/-- `|φ|²`. -/
noncomputable def ffn (u : A × Fin 2 → ℝ) (k : ℝ × ℝ) : ℝ := ffm 1 u k

lemma ffm_mono {D E : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ x : Fin 2 → ℝ, x ⬝ᵥ D *ᵥ x ≤ x ⬝ᵥ E *ᵥ x)
    (u : A × Fin 2 → ℝ) (k : ℝ × ℝ) : ffm D u k ≤ ffm E u k := add_le_add (h _) (h _)

lemma ffm_smul (c : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (u : A × Fin 2 → ℝ) (k : ℝ × ℝ) :
    ffm (c • D) u k = c * ffm D u k := by
  unfold ffm; simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

lemma ffn_nonneg (u : A × Fin 2 → ℝ) (k : ℝ × ℝ) : 0 ≤ ffn u k := by
  unfold ffn ffm
  simp only [one_mulVec, dotProduct]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

variable {D : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hD : ∀ i j, Integrable (fun k => D k i j) μ₂)

include hD

lemma integrable_mul_cosS (i j : Fin 2) (z : Site) :
    Integrable (fun k => D k i j * cos (dotS z k)) μ₂ :=
  (hD i j).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun k => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma integrable_ffm (u : A × Fin 2 → ℝ) : Integrable (fun k => ffm (D k) u k) μ₂ := by
  simp_rw [ffm_eq]
  exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    (integrable_mul_cosS hD _ _ _).const_mul _

/-- The quadratic form of the truncation. -/
theorem quad_tm_kr (u : A × Fin 2 → ℝ) : u ⬝ᵥ tm (kr D) A *ᵥ u = ∫ k, ffm (D k) u k ∂μ₂ := by
  simp_rw [ffm_eq]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    (integrable_mul_cosS hD _ _ _).const_mul _]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (integrable_mul_cosS hD _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, tm, kr]; ring

omit hD in
lemma integral_ffn (u : A × Fin 2 → ℝ) : ∫ k, ffn u k ∂μ₂ = u ⬝ᵥ u := by
  have h := quad_tm_kr (A := A) (D := fun _ => 1) (fun i j => integrable_const _) u
  unfold ffn
  rw [← h]
  congr 1
  have : tm (kr fun _ => 1) A = 1 := by
    ext p q
    unfold tm kr
    rw [integral_const_mul, integral_cosS, Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : p = q
    · subst h1; simp
    · rw [ite_eq_right h1]
      by_cases h2 : p.2 = q.2
      · have h3 : p.1.1 - q.1.1 ≠ 0 := fun h => h1 (Prod.ext (Subtype.ext (sub_eq_zero.mp h)) h2)
        rw [ite_eq_right h3, mul_zero]
      · rw [ite_eq_right h2, zero_mul]
  rw [this, one_mulVec]

omit hD in
lemma tm_symm {M : Site → Matrix (Fin 2) (Fin 2) ℝ} (hs : ∀ z, (M z)ᵀ = M z) (he : ∀ z, M (-z) = M z) :
    (tm M A)ᵀ = tm M A := by
  ext p q
  simp only [Matrix.transpose_apply, tm]
  rw [← he, neg_sub]
  exact congrFun (congrFun (hs _) _) _

omit hD in
lemma kr_symm (hs : ∀ k, (D k)ᵀ = D k) (z : Site) : (kr D z)ᵀ = kr D z := by
  ext i j
  simp only [Matrix.transpose_apply, kr]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have := congrFun (congrFun (hs k) i) j
  rw [Matrix.transpose_apply] at this
  dsimp only; rw [this]

omit hD in
lemma kr_even (z : Site) : kr D (-z) = kr D z := by
  ext i j; unfold kr; simp_rw [dotS_neg, cos_neg]

end

/-! ### Jensen's inequality -/

lemma exists_eig {N : Type*} [Fintype N] [DecidableEq N] {G : Matrix N N ℝ} (hG : G.PosDef) :
    ∃ (l : N → ℝ) (ψ : N → N → ℝ), (∀ a, 0 < l a) ∧ G.det = ∏ a, l a ∧
      (∀ a, ψ a ⬝ᵥ ψ a = 1) ∧ (∀ x y : N → ℝ, ∑ a, (x ⬝ᵥ ψ a) * (y ⬝ᵥ ψ a) = x ⬝ᵥ y) ∧
      ∀ a, G *ᵥ ψ a = l a • ψ a := by
  have hH := hG.isHermitian
  set U : Matrix N N ℝ := (hH.eigenvectorUnitary : Matrix N N ℝ) with hU
  have h1 : U * Uᵀ = 1 := by
    have : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h2 : Uᵀ * U = 1 := by
    have : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨hH.eigenvalues, fun a => Uᵀ a, hG.eigenvalues_pos, ?_, fun a => ?_, fun x y => ?_,
    fun a => ?_⟩
  · have := hH.det_eq_prod_eigenvalues
    simpa using this
  · have := congrFun (congrFun h2 a) a
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at this
    exact this
  · have h3 : ∀ z : N → ℝ, ∀ a, z ⬝ᵥ Uᵀ a = (Uᵀ *ᵥ z) a := fun z a => by
      rw [dotProduct_comm]; rfl
    simp_rw [h3]
    change (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h1, one_mulVec]
  · have := hH.mulVec_eigenvectorBasis a
    rw [← hH.eigenvectorUnitary_transpose_apply] at this
    exact this

lemma eig_quad {N : Type*} [Fintype N] {G : Matrix N N ℝ} (hs : Gᵀ = G) {l : N → ℝ} {ψ : N → N → ℝ}
    (h1 : ∀ x y : N → ℝ, ∑ a, (x ⬝ᵥ ψ a) * (y ⬝ᵥ ψ a) = x ⬝ᵥ y) (h2 : ∀ a, G *ᵥ ψ a = l a • ψ a)
    (x : N → ℝ) : x ⬝ᵥ G *ᵥ x = ∑ a, l a * (x ⬝ᵥ ψ a) ^ 2 := by
  rw [← h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (G *ᵥ x) ⬝ᵥ ψ a = l a * (x ⬝ᵥ ψ a) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, h2, smul_dotProduct,
      smul_eq_mul, dotProduct_comm]
  rw [this]; ring

/-- The pointwise form of Jensen's inequality (tangent lines of the logarithm). -/
lemma jensen_pt {N : Type*} [Fintype N] {l : N → ℝ} {ψ : N → N → ℝ} (hl : ∀ a, 0 < l a)
    (h1 : ∀ x y : N → ℝ, ∑ a, (x ⬝ᵥ ψ a) * (y ⬝ᵥ ψ a) = x ⬝ᵥ y) {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.PosDef) (E : Matrix (Fin 2) N ℝ) {s : ℝ} (hE : E * Eᵀ = s • 1) :
    s * log D.det ≤ ∑ a, ((log (l a) - 1) * ((E *ᵥ ψ a) ⬝ᵥ (E *ᵥ ψ a)) +
      ((E *ᵥ ψ a) ⬝ᵥ D *ᵥ (E *ᵥ ψ a)) / l a) := by
  obtain ⟨m, η, hm, hdet, hη1, hη2, hη3⟩ := exists_eig hD
  have hsum : ∀ b, ∑ a, ((E *ᵥ ψ a) ⬝ᵥ η b) ^ 2 = s := fun b => by
    have h2 : ∀ a, (E *ᵥ ψ a) ⬝ᵥ η b = (Eᵀ *ᵥ η b) ⬝ᵥ ψ a := fun a => by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp_rw [h2, sq]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hE, smul_mulVec,
      one_mulVec, smul_dotProduct, hη1, smul_eq_mul, mul_one]
  rw [hdet, log_prod fun b _ => (hm b).ne', Finset.mul_sum]
  have h3 : ∀ a, (log (l a) - 1) * ((E *ᵥ ψ a) ⬝ᵥ (E *ᵥ ψ a)) +
      ((E *ᵥ ψ a) ⬝ᵥ D *ᵥ (E *ᵥ ψ a)) / l a =
      ∑ b, ((E *ᵥ ψ a) ⬝ᵥ η b) ^ 2 * (log (l a) - 1 + m b / l a) := fun a => by
    rw [eig_quad (PosDef_symm hD) hη2 hη3, ← hη2 (E *ᵥ ψ a) (E *ᵥ ψ a), Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← hsum b, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h4 := log_le_sub_one_of_pos (div_pos (hm b) (hl a))
  rw [log_div (hm b).ne' (hl a).ne'] at h4
  linarith

/-- The Dirichlet determinant is at least the exponential of the mean of the logarithm of the
symbol. -/
theorem jensen_det {D : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hD : ∀ i j, Integrable (fun k => D k i j) μ₂)
    (hpos : ∀ᵐ k ∂μ₂, (D k).PosDef) (hint : Integrable (fun k => log (D k).det) μ₂) (A : Finset Site)
    (hG : (tm (kr D) A).PosDef) :
    A.card * ∫ k, log (D k).det ∂μ₂ ≤ log (tm (kr D) A).det := by
  obtain ⟨l, ψ, hl, hdet, hψ1, hψ2, hψ3⟩ := exists_eig hG
  rw [← integral_const_mul]
  have h1 : ∀ᵐ k ∂μ₂, A.card * log (D k).det ≤
      ∑ a, ((log (l a) - 1) * ffn (ψ a) k + ffm (D k) (ψ a) k / l a) := by
    filter_upwards [hpos] with k hk
    have e1 := jensen_pt hl hψ2 hk _ (rowM_mul fun v : A => cos (dotS v.1 k))
    have e2 := jensen_pt hl hψ2 hk _ (rowM_mul fun v : A => sin (dotS v.1 k))
    have e3 : (∑ v : A, cos (dotS v.1 k) ^ 2) + ∑ v : A, sin (dotS v.1 k) ^ 2 = A.card := by
      rw [← Finset.sum_add_distrib]
      simp [cos_sq_add_sin_sq]
    rw [← e3, add_mul]
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold ffn ffm
    rw [one_mulVec, one_mulVec]; ring
  have i1 : ∀ a, Integrable (fun k => (log (l a) - 1) * ffn (ψ a) k) μ₂ := fun a =>
    (integrable_ffm (D := fun _ => 1) (fun i j => integrable_const _) (ψ a)).const_mul _
  have i2 : ∀ a, Integrable (fun k => ffm (D k) (ψ a) k / l a) μ₂ := fun a =>
    (integrable_ffm hD (ψ a)).div_const _
  refine (integral_mono_ae (hint.const_mul _)
    (integrable_finsetSum _ fun a _ => (i1 a).add (i2 a)) h1).trans (le_of_eq ?_)
  rw [integral_finsetSum _ fun a _ => (i1 a).add (i2 a), hdet, log_prod fun a _ => (hl a).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  have e4 := integral_add (i1 a) (i2 a)
  refine e4.trans ?_
  rw [integral_const_mul, integral_div, integral_ffn, ← quad_tm_kr hD, hψ3, dotProduct_smul, hψ1,
    smul_eq_mul, mul_one, mul_one, div_self (hl a).ne']
  ring

/-! ### Kernels with summable entries -/

/-- The symbol of a summable kernel. -/
noncomputable def symb (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∑' z, M z i j * cos (dotS z k)

section

variable {M : Site → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, Summable fun z => |M z i j|)

include hM

lemma summable_symb (i j : Fin 2) (k : ℝ × ℝ) : Summable fun z => M z i j * cos (dotS z k) :=
  Summable.of_norm_bounded (hM i j) fun z => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

lemma continuous_symb (i j : Fin 2) : Continuous fun k => symb M k i j :=
  continuous_tsum (fun z => by fun_prop) (hM i j) fun z k => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

lemma abs_symb_le (i j : Fin 2) (k : ℝ × ℝ) : |symb M k i j| ≤ ∑' z, |M z i j| := by
  refine (norm_tsum_le_tsum_norm (summable_symb hM i j k).norm).trans
    ((summable_symb hM i j k).norm.tsum_le_tsum (fun z => ?_) (hM i j))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

lemma integrable_symb (i j : Fin 2) : Integrable (fun k => symb M k i j) μ₂ :=
  integrable_μ₂_of_continuous (continuous_symb hM i j) (abs_symb_le hM i j)

/-- The Fourier coefficients of a product. -/
lemma integral_symb_mul (i j : Fin 2) {g : ℝ × ℝ → ℝ} (hg : Integrable g μ₂) :
    HasSum (fun z => M z i j * ∫ k, g k * cos (dotS z k) ∂μ₂) (∫ k, symb M k i j * g k ∂μ₂) := by
  have h1 : ∀ z, Integrable (fun k => M z i j * (g k * cos (dotS z k))) μ₂ := fun z =>
    (hg.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun k => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).const_mul _
  have h2 : Summable fun z => ∫ k, ‖M z i j * (g k * cos (dotS z k))‖ ∂μ₂ := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun _ => norm_nonneg _) (fun z => ?_)
      ((hM i j).mul_right (∫ k, ‖g k‖ ∂μ₂))
    rw [← integral_const_mul]
    refine integral_mono (h1 z).norm (hg.norm.const_mul _) fun k => ?_
    dsimp only
    rw [norm_mul, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) ?_) (abs_nonneg _)
    exact abs_cos_le_one _
  have h3 := hasSum_integral_of_summable_integral_norm h1 h2
  simp_rw [integral_const_mul] at h3
  convert h3 using 1
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only [symb]
  rw [← tsum_mul_right]
  exact tsum_congr fun z => by ring

/-- The kernel of the symbol is the kernel. -/
theorem kr_symb (he : ∀ z, M (-z) = M z) : kr (symb M) = M := by
  funext w
  ext i j
  have h := integral_symb_mul hM i j (integrable_cosS w)
  unfold kr
  rw [← h.tsum_eq]
  have h1 : ∀ z, M z i j * ∫ k, cos (dotS w k) * cos (dotS z k) ∂μ₂ =
      (if z = w then M w i j / 2 else 0) + if z = -w then M w i j / 2 else 0 := fun z => by
    rw [integral_cosS_mul]
    by_cases h1 : z = w
    · subst h1
      by_cases h2 : z = -z
      · rw [ite_eq_left rfl, ite_eq_left h2, ite_eq_left rfl, ite_eq_left h2]; ring
      · rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_left rfl, ite_eq_right h2]; ring
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1]
      by_cases h2 : z = -w
      · have h3 : w = -z := by rw [h2, neg_neg]
        rw [ite_eq_left h3, ite_eq_left h2, h2, he]; ring
      · have h3 : ¬ w = -z := fun h => h2 (by rw [h, neg_neg])
        rw [ite_eq_right h3, ite_eq_right h2]; ring
  simp_rw [h1]
  have s1 : HasSum (fun z => if z = w then M w i j / 2 else 0) (M w i j / 2) := hasSum_ite_eq _ _
  have s2 : HasSum (fun z => if z = -w then M w i j / 2 else 0) (M w i j / 2) := hasSum_ite_eq _ _
  rw [(s1.add s2).tsum_eq]; ring

omit hM in
lemma symb_symm (hs : ∀ z, (M z)ᵀ = M z) (k : ℝ × ℝ) : (symb M k)ᵀ = symb M k := by
  ext i j
  simp only [Matrix.transpose_apply, symb]
  exact tsum_congr fun z => by
    have := congrFun (congrFun (hs z) i) j
    rw [Matrix.transpose_apply] at this
    rw [this]

end

/-! ### Fejér sums -/

/-- The box `{0, …, N - 1}²`. -/
def box0 (N : ℕ) : Finset Site := Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N

lemma card_box0 (N : ℕ) : (box0 N).card = N ^ 2 := by simp [box0, sq]

lemma card_Ico_shift (N : ℕ) (z : ℤ) :
    ((Finset.Ico (0 : ℤ) N).filter fun a => a - z ∉ Finset.Ico (0 : ℤ) N).card ≤ z.natAbs := by
  rcases le_total 0 z with h | h
  · refine (Finset.card_le_card (t := Finset.Ico 0 z) fun a ha => ?_).trans (by rw [Int.card_Ico]; omega)
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha ⊢
    omega
  · refine (Finset.card_le_card (t := Finset.Ico (N + z) N) fun a ha => ?_).trans (by rw [Int.card_Ico]; omega)
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha ⊢
    omega

/-- The number of `v ∈ B_N` with `v - z ∉ B_N`. -/
lemma card_box_shift (N : ℕ) (z : Site) :
    ((box0 N).filter fun v => v - z ∉ box0 N).card ≤ N * (z.1.natAbs + z.2.natAbs) := by
  have h1 : ((box0 N).filter fun v => v - z ∉ box0 N) ⊆
      (((Finset.Ico (0 : ℤ) N).filter fun a => a - z.1 ∉ Finset.Ico (0 : ℤ) N) ×ˢ Finset.Ico (0 : ℤ) N) ∪
        (Finset.Ico (0 : ℤ) N ×ˢ (Finset.Ico (0 : ℤ) N).filter fun a => a - z.2 ∉ Finset.Ico (0 : ℤ) N) := by
    intro v hv
    simp only [box0, Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_Ico,
      Prod.fst_sub, Prod.snd_sub] at hv ⊢
    omega
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  have h2 := card_Ico_shift N z.1
  have h3 := card_Ico_shift N z.2
  have h4 : (Finset.Ico (0 : ℤ) N).card = N := by simp
  rw [h4, mul_add]
  exact add_le_add ((Nat.mul_le_mul_right _ h2).trans (le_of_eq (mul_comm _ _)))
    (Nat.mul_le_mul_left _ h3)

/-- Fejér means of an absolutely convergent series. -/
theorem fejer {F : Site → ℝ} (hF : Summable F) :
    Tendsto (fun N : ℕ => (∑ v ∈ box0 N, ∑ w ∈ box0 N, F (v - w)) / (N : ℝ) ^ 2) atTop
      (𝓝 (∑' z, F z)) := by
  set c : ℕ → Site → ℝ := fun N z => (((box0 N).filter fun v => v - z ∈ box0 N).card : ℝ) / (N : ℝ) ^ 2
    with hc
  have h1 : ∀ N, (∑ v ∈ box0 N, ∑ w ∈ box0 N, F (v - w)) / (N : ℝ) ^ 2 = ∑' z, c N z * F z := by
    intro N
    have e1 : ∀ v, ∑ w ∈ box0 N, F (v - w) = ∑' z, if v - z ∈ box0 N then F z else 0 := fun v => by
      rw [← (Equiv.subLeft v).tsum_eq (fun z => if v - z ∈ box0 N then F z else 0)]
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      rw [tsum_eq_sum (s := box0 N) fun w hw => ite_eq_right hw]
      exact Finset.sum_congr rfl fun w hw => (ite_eq_left hw).symm
    have e2 : ∀ v, Summable fun z => if v - z ∈ box0 N then F z else 0 := fun v => by
      refine Summable.of_norm_bounded hF.norm fun z => ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    simp_rw [e1]
    rw [← Summable.tsum_finsetSum fun v _ => e2 v, ← tsum_div_const]
    refine tsum_congr fun z => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc]; ring
  simp_rw [h1]
  have hle : ∀ N z, c N z ≤ 1 := fun N z => by
    refine div_le_one_of_le₀ ?_ (by positivity)
    have := Finset.card_filter_le (box0 N) fun v => v - z ∈ box0 N
    rw [card_box0] at this
    exact_mod_cast this
  have h0 : ∀ N z, 0 ≤ c N z := fun N z => by simp only [hc]; positivity
  refine tendsto_tsum_of_dominated_convergence hF.norm (fun z => ?_) (Eventually.of_forall fun N z => ?_)
  · have h2 : Tendsto (fun N : ℕ => c N z) atTop (𝓝 1) := by
      set m : ℝ := ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) with hm
      have h3 : Tendsto (fun N : ℕ => 1 - m / (N : ℝ)) atTop (𝓝 1) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat m).const_sub 1
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_
        (Eventually.of_forall fun N => hle N z)
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have h4 := card_box_shift N z
      have h5 := Finset.card_filter_add_card_filter_not (s := box0 N) fun v => v - z ∈ box0 N
      rw [card_box0] at h5
      have h6 : (((box0 N).filter fun v => v - z ∈ box0 N).card : ℝ) +
          (((box0 N).filter fun v => v - z ∉ box0 N).card : ℝ) = (N : ℝ) ^ 2 := by exact_mod_cast h5
      have h7 : (((box0 N).filter fun v => v - z ∉ box0 N).card : ℝ) ≤ N * m := by
        rw [hm]; exact_mod_cast h4
      simp only [hc]
      rw [le_div_iff₀ (by positivity)]
      have e : (1 - m / (N : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 - N * m := by field_simp
      rw [e]; linarith
    simpa using h2.mul_const (F z)
  · rw [norm_mul, Real.norm_of_nonneg (h0 N z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle N z)

/-- The symbol of a positive kernel is positive. -/
theorem symb_nonneg {M : Site → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, Summable fun z => |M z i j|)
    (hp : ∀ (A : Finset Site) (u : A × Fin 2 → ℝ), 0 ≤ u ⬝ᵥ tm M A *ᵥ u) (k : ℝ × ℝ) (x : Fin 2 → ℝ) :
    0 ≤ x ⬝ᵥ symb M k *ᵥ x := by
  set F : Site → ℝ := fun z => ∑ i, ∑ j, x i * x j * (M z i j * cos (dotS z k)) with hF
  have h1 : Summable F := summable_sum fun i _ => summable_sum fun j _ =>
    (summable_symb hM i j k).mul_left _
  have h2 : ∑' z, F z = x ⬝ᵥ symb M k *ᵥ x := by
    rw [hF, Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (summable_symb hM i j k).mul_left _]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => (summable_symb hM i j k).mul_left _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left, symb]; ring
  rw [← h2]
  refine ge_of_tendsto (fejer h1) (Eventually.of_forall fun N => div_nonneg ?_ (by positivity))
  have h3 := hp (box0 N) fun p => x p.2 * cos (dotS p.1.1 k)
  have h4 := hp (box0 N) fun p => x p.2 * sin (dotS p.1.1 k)
  refine (add_nonneg h3 h4).trans (le_of_eq ?_)
  simp only [dotProduct, mulVec, tm, Finset.mul_sum, Fintype.sum_prod_type, hF]
  rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort (box0 N)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 2)) (t := Finset.univ), ← Finset.sum_coe_sort (box0 N)]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dotS_sub, cos_sub]; ring

/-! ### The discrete Laplacian -/

/-- `∑ |u|² ≤ K² ∫ sym |φ_u|²` if `v + K e₁ ∉ A` for `v ∈ A`. -/
theorem poincare (A : Finset Site) (u : A × Fin 2 → ℝ) {K : ℕ} (hK : ∀ v ∈ A, v + ((K : ℤ), 0) ∉ A) :
    u ⬝ᵥ u ≤ (K : ℝ) ^ 2 * ∫ k, sym k * ffn u k ∂μ₂ := by
  classical
  -- the function `(e^{i K k₁} - 1) φ_u` has the square norm `2 |u|²`; use `|e^{iKk}-1| ≤ K |e^{ik}-1|`
  have i0 : Integrable (fun k => sym k * ffn u k) μ₂ := by
    have := integrable_ffm (A := A) (D := fun k => sym k • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun i j => integrable_μ₂_of_continuous (C := 8) (by simp only [Matrix.smul_apply]; fun_prop)
        fun k => by
          rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sym_nonneg k)]
          have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
            rw [Matrix.one_apply]; split_ifs <;> simp
          exact (mul_le_of_le_one_right (sym_nonneg k) h1).trans (sym_le k)) u
    refine this.congr (Eventually.of_forall fun k => ?_)
    dsimp only; rw [ffm_smul]; rfl
  have h1 : ∀ k, (2 - 2 * cos (dotS ((K : ℤ), 0) k)) * ffn u k ≤ (K : ℝ) ^ 2 * (sym k * ffn u k) := by
    intro k
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (ffn_nonneg u k)
    have h2 := norm_ch_sub_one (K : ℤ) k.1
    have h3 : ‖ch (K : ℤ) k.1 - 1‖ ^ 2 = 2 - 2 * cos (dotS ((K : ℤ), 0) k) := by
      have h4 := norm_sq_ch_one ((K : ℤ) * k.1)
      have h5 : ch 1 ((K : ℤ) * k.1) = ch (K : ℤ) k.1 := by unfold ch; congr 1; push_cast; ring
      rw [h5] at h4
      rw [h4, dotS]; simp
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [h3, mul_pow, sq_abs] at h6
    refine h6.trans ?_
    have h7 := le_sym k
    push_cast
    exact mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
  have h2 : ∫ k, cos (dotS ((K : ℤ), 0) k) * ffn u k ∂μ₂ = 0 := by
    have e1 : ∀ k, cos (dotS ((K : ℤ), 0) k) * ffn u k = ∑ p, ∑ q, u p * u q *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2 *
          (cos (dotS (p.1.1 - q.1.1) k) * cos (dotS ((K : ℤ), 0) k))) := fun k => by
      unfold ffn
      rw [ffm_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have i1 : ∀ z w : Site, Integrable (fun k => cos (dotS z k) * cos (dotS w k)) μ₂ := fun z w =>
      integrable_μ₂_of_continuous (C := 1) (by fun_prop) fun k => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)
    simp_rw [e1]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      ((i1 _ _).const_mul _).const_mul _]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => ((i1 _ _).const_mul _).const_mul _]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_cosS_mul]
    have n1 : ¬ p.1.1 - q.1.1 = ((K : ℤ), 0) := fun h => hK q.1.1 q.1.2 (by
      rw [← h, add_sub_cancel]; exact p.1.2)
    have n2 : ¬ p.1.1 - q.1.1 = -((K : ℤ), (0 : ℤ)) := fun h => hK p.1.1 p.1.2 (by
      have : p.1.1 + ((K : ℤ), (0 : ℤ)) = q.1.1 := by
        rw [← neg_neg ((K : ℤ), (0 : ℤ)), ← h]; abel
      rw [this]; exact q.1.2)
    rw [ite_eq_right n1, ite_eq_right n2]; simp
  have i2 : Integrable (ffn u) μ₂ :=
    integrable_ffm (D := fun _ => 1) (fun i j => integrable_const _) u
  have i3 : Integrable (fun k => cos (dotS ((K : ℤ), 0) k) * ffn u k) μ₂ :=
    i2.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun k => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have h3 : ∫ k, (2 - 2 * cos (dotS ((K : ℤ), 0) k)) * ffn u k ∂μ₂ = 2 * (u ⬝ᵥ u) := by
    have e : ∀ k, (2 - 2 * cos (dotS ((K : ℤ), 0) k)) * ffn u k =
        2 * ffn u k - 2 * (cos (dotS ((K : ℤ), 0) k) * ffn u k) := fun k => by ring
    simp_rw [e]
    rw [integral_sub (i2.const_mul 2) (i3.const_mul 2), integral_const_mul, integral_const_mul, h2,
      integral_ffn]; ring
  have h4 : ∫ k, (2 - 2 * cos (dotS ((K : ℤ), 0) k)) * ffn u k ∂μ₂ ≤
      ∫ k, (K : ℝ) ^ 2 * (sym k * ffn u k) ∂μ₂ := by
    refine integral_mono ?_ (i0.const_mul _) h1
    refine ((i2.const_mul 2).sub (i3.const_mul 2)).congr (Eventually.of_forall fun k => ?_)
    simp only [Pi.sub_apply]; ring
  rw [h3, integral_const_mul] at h4
  have h5 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith

end LJ.Low
