import LJLow.Harm
import LJLow.GaussShift

/-!
# The quadratic form of a square

For displacements `y` of finitely many lattice sites, and a measurable set `D` of positions, the form
`½ ∑ Q_J (v - w) (y_v - y_w)² + ∫_D (∑ ∇G (x - v) y_v)² dx` is given by a symmetric matrix `TM`.  On the
displacements which vanish outside a set of inner sites it is at least the form of `S.MJ G J`, up to a small
multiple of the square norm.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped Real

namespace LJ.Low

open LJ

/-! ### The gradient in coordinates -/

namespace Ker

variable (G : Ker)

lemma dF_add (x ζ η : Plane) : G.dF x (ζ + η) = G.dF x ζ + G.dF x η := by
  unfold dF
  rw [← neg_add, ← integral_add (G.integrable_d x ζ) (G.integrable_d x η)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inner_add_left]; ring

/-- The partial derivatives at `x - v`. -/
noncomputable def gf (ℓ : ℝ) (v : Site) (i : Fin 2) (x : Plane) : ℝ :=
  G.dF (x - triPoint ℓ v) (EuclideanSpace.single i 1)

lemma dF_coord (x ζ : Plane) : G.dF x ζ = ∑ i, ζ i * G.dF x (EuclideanSpace.single i 1) := by
  have h : ζ = ζ 0 • EuclideanSpace.single 0 (1 : ℝ) + ζ 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [h]
  rw [dF_add, dF_smul, dF_smul, Fin.sum_univ_two]

lemma continuous_gf (ℓ : ℝ) (v : Site) (i : Fin 2) : Continuous (G.gf ℓ v i) :=
  (G.continuous_dF _).comp (continuous_id.sub continuous_const)

variable {G}

lemma Rapid.gf_le (h : G.Rapid) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ : ℝ) (v : Site) (i : Fin 2) (x : Plane),
    |G.gf ℓ v i x| ≤ C * dcy (63 : ℕ) (x - triPoint ℓ v) := by
  obtain ⟨C, hC, h1⟩ := h 63
  refine ⟨C, hC, fun ℓ v i x => ((h1 _).2.1 _).trans (le_of_eq ?_)⟩
  rw [PiLp.norm_single, norm_one, mul_one]

lemma Rapid.integrable_gf (h : G.Rapid) (ℓ : ℝ) (v w : Site) (i j : Fin 2) :
    Integrable fun x => G.gf ℓ v i x * G.gf ℓ w j x := by
  obtain ⟨C, hC, h1⟩ := h.gf_le
  refine (((integrable_dcy3 (triPoint ℓ v)).const_mul C).mul_const C).mono'
    ((G.continuous_gf ℓ v i).mul (G.continuous_gf ℓ w j)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul ((h1 ℓ v i x).trans (mul_le_mul_of_nonneg_left (dcy_mono (by norm_num) _) hC)) ?_
    (abs_nonneg _) (mul_nonneg hC (dcy_pos _ _).le)
  exact (h1 ℓ w j x).trans (mul_le_of_le_one_right hC (dcy_le_one (by norm_num) _))

end Ker

section
variable {κ : Type} [Fintype κ]

lemma sum_dF (G : Ker) (ℓ : ℝ) (z : κ → Site) (y : κ → Plane) (x : Plane) :
    ∑ v, G.dF (x - triPoint ℓ (z v)) (y v) = ∑ p : κ × Fin 2, co y p * G.gf ℓ (z p.1) p.2 x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => G.dF_coord _ _

/-- The matrix of the integral over `D`. -/
noncomputable def GM (G : Ker) (ℓ : ℝ) (z : κ → Site) (D : Set Plane) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ :=
  fun p q => ∫ x in D, G.gf ℓ (z p.1) p.2 x * G.gf ℓ (z q.1) q.2 x

lemma GM_quad {G : Ker} (hr : G.Rapid) (ℓ : ℝ) (z : κ → Site) (D : Set Plane) (u : κ × Fin 2 → ℝ) :
    u ⬝ᵥ GM G ℓ z D *ᵥ u = ∫ x in D, (∑ p, u p * G.gf ℓ (z p.1) p.2 x) ^ 2 := by
  have e : ∀ x, (∑ p, u p * G.gf ℓ (z p.1) p.2 x) ^ 2 =
      ∑ p, ∑ q, u p * u q * (G.gf ℓ (z p.1) p.2 x * G.gf ℓ (z q.1) q.2 x) := fun x => by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hi : ∀ p q : κ × Fin 2, IntegrableOn (fun x => u p * u q *
      (G.gf ℓ (z p.1) p.2 x * G.gf ℓ (z q.1) q.2 x)) D := fun p q =>
    ((hr.integrable_gf ℓ (z p.1) (z q.1) p.2 q.2).const_mul _).integrableOn
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hi p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  unfold GM; ring

lemma integrable_gf_sum {G : Ker} (hr : G.Rapid) (ℓ : ℝ) (z : κ → Site) (u : κ × Fin 2 → ℝ) :
    Integrable fun x => (∑ p, u p * G.gf ℓ (z p.1) p.2 x) ^ 2 := by
  have e : ∀ x, (∑ p, u p * G.gf ℓ (z p.1) p.2 x) ^ 2 =
      ∑ p, ∑ q, u p * u q * (G.gf ℓ (z p.1) p.2 x * G.gf ℓ (z q.1) q.2 x) := fun x => by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp_rw [e]
  exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    (hr.integrable_gf ℓ (z p.1) (z q.1) p.2 q.2).const_mul _

/-- The truncation of a kernel to labelled sites. -/
def tmz (M : Site → Matrix (Fin 2) (Fin 2) ℝ) (z : κ → Site) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ :=
  fun p q => M (z p.1 - z q.1) p.2 q.2

/-- Plancherel. -/
lemma GM_univ {G : Ker} (hr : G.Rapid) (ℓ : ℝ) (z : κ → Site) (u : κ × Fin 2 → ℝ) :
    ∫ x, (∑ p, u p * G.gf ℓ (z p.1) p.2 x) ^ 2 = u ⬝ᵥ tmz (hK G.sqr ℓ) z *ᵥ u := by
  have h := (G.grad_plancherel hr (fun v => triPoint ℓ (z v)) fun v => (WithLp.toLp 2 fun i => u (v, i) : Plane)).2
  simp_rw [sum_dF G ℓ z] at h
  refine h.trans ?_
  simp only [dotProduct, mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [bf, tmz, hK, Matrix.neg_apply, triPoint_sub', Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The integral outside `D`. -/
lemma tail_quad {G : Ker} (hr : G.Rapid) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ : ℝ) {κ : Type} [Fintype κ] (z : κ → Site)
    (D : Set Plane) (b : ℝ), MeasurableSet D → 0 ≤ b → (∀ x ∉ D, ∀ v, b ≤ ‖x - triPoint ℓ (z v)‖) →
    ∀ u : κ × Fin 2 → ℝ, ∫ x in Dᶜ, (∑ p, u p * G.gf ℓ (z p.1) p.2 x) ^ 2 ≤
      C * ((1 + b) ^ 60)⁻¹ * Fintype.card κ * (u ⬝ᵥ u) := by
  obtain ⟨C, hC, h1⟩ := hr.gf_le
  set I := ∫ x : Plane, dcy (3 : ℕ) x with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => (dcy_pos _ _).le
  refine ⟨2 * C ^ 2 * I, by positivity, fun ℓ κ _ z D b hD hb hfar u => ?_⟩
  have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  set E := C ^ 2 * ((1 + b) ^ 60)⁻¹ with hE
  have hE0 : 0 ≤ E := by positivity
  have hpt : ∀ x ∈ Dᶜ, (∑ p, u p * G.gf ℓ (z p.1) p.2 x) ^ 2 ≤
      (u ⬝ᵥ u) * ∑ p : κ × Fin 2, E * dcy (3 : ℕ) (x - triPoint ℓ (z p.1)) := fun x hx => by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have e : ∑ p, u p ^ 2 = u ⬝ᵥ u := Finset.sum_congr rfl fun _ _ => pow_two _
    rw [e]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) hu0
    have a1 := h1 ℓ (z p.1) p.2 x
    have a2 := dcy_far (r := (63 : ℕ)) (s := (3 : ℕ)) (by norm_num) hb (hfar x hx p.1)
    have a3 : (1 + b) ^ (-(((63 : ℕ) : ℝ) - (3 : ℕ))) = ((1 + b) ^ 60)⁻¹ := by
      rw [show -(((63 : ℕ) : ℝ) - (3 : ℕ)) = -((60 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    rw [a3] at a2
    have a4 := dcy_le_one (r := (63 : ℕ)) (by norm_num) (x - triPoint ℓ (z p.1))
    have a5 := dcy_pos (63 : ℕ) (x - triPoint ℓ (z p.1))
    calc G.gf ℓ (z p.1) p.2 x ^ 2 = |G.gf ℓ (z p.1) p.2 x| ^ 2 := (sq_abs _).symm
      _ ≤ (C * dcy (63 : ℕ) (x - triPoint ℓ (z p.1))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
      _ = C ^ 2 * (dcy (63 : ℕ) (x - triPoint ℓ (z p.1)) * dcy (63 : ℕ) (x - triPoint ℓ (z p.1))) := by ring
      _ ≤ C ^ 2 * (1 * (((1 + b) ^ 60)⁻¹ * dcy (3 : ℕ) (x - triPoint ℓ (z p.1)))) := by gcongr
      _ = _ := by rw [hE]; ring
  have hi : ∀ p : κ × Fin 2, Integrable fun x => E * dcy (3 : ℕ) (x - triPoint ℓ (z p.1)) := fun p =>
    (integrable_dcy3 _).const_mul _
  have hi2 : Integrable fun x => (u ⬝ᵥ u) * ∑ p : κ × Fin 2, E * dcy (3 : ℕ) (x - triPoint ℓ (z p.1)) :=
    (integrable_finsetSum _ fun p _ => hi p).const_mul _
  refine (setIntegral_mono_on (integrable_gf_sum hr ℓ z u).integrableOn hi2.integrableOn hD.compl hpt).trans ?_
  refine (setIntegral_le_integral hi2 (Eventually.of_forall fun x => mul_nonneg hu0
    (Finset.sum_nonneg fun p _ => mul_nonneg hE0 (dcy_pos _ _).le))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun p _ => hi p]
  have e : ∀ p : κ × Fin 2, ∫ x, E * dcy (3 : ℕ) (x - triPoint ℓ (z p.1)) = E * I := fun p => by
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => dcy (3 : ℕ) x)]
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, hE]
  push_cast; ring

end

/-! ### The pair terms -/

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The matrix of the pair terms. -/
noncomputable def PM (J : ℝ) (z : κ → Site) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ := fun p q =>
  (if p.1 = q.1 then ∑ u, S.QJ J (z p.1 - z u) p.2 q.2 else 0) - S.QJ J (z p.1 - z q.1) p.2 q.2

/-- The pair form. -/
noncomputable def pf (J : ℝ) (z : κ → Site) (y : κ → Plane) : ℝ :=
  1 / 2 * ∑ v, ∑ w, bf (S.QJ J (z v - z w)) (y v - y w) (y v - y w)

omit [DecidableEq κ] in
lemma bf_sub_sub {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.transpose = M) (a b : Plane) :
    bf M (a - b) (a - b) = bf M a a + bf M b b - 2 * bf M a b := by
  have hs' : M 1 0 = M 0 1 := congrFun (congrFun hM 0) 1
  simp only [bf_eq, hs', PiLp.sub_apply]; ring

lemma PM_quad (J : ℝ) (z : κ → Site) (y : κ → Plane) : co y ⬝ᵥ S.PM J z *ᵥ co y = S.pf J z y := by
  set q : κ → κ → ℝ := fun v w => bf (S.QJ J (z v - z w)) (y v) (y v) with hq
  set r : κ → κ → ℝ := fun v w => bf (S.QJ J (z v - z w)) (y v) (y w) with hr
  have e1 : co y ⬝ᵥ S.PM J z *ᵥ co y = ∑ v, ∑ w, (q v w - r v w) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_sub_distrib]
    have a1 : ∀ i, co y (v, i) * ∑ w, ∑ j, S.PM J z (v, i) (w, j) * co y (w, j) =
        ∑ j, ∑ u, y v i * y v j * S.QJ J (z v - z u) i j - ∑ w, ∑ j, y v i * y w j * S.QJ J (z v - z w) i j := by
      intro i
      have a2 : ∀ w, ∑ j, S.PM J z (v, i) (w, j) * co y (w, j) =
          (if v = w then ∑ j, (∑ u, S.QJ J (z v - z u) i j) * y v j else 0) -
            ∑ j, S.QJ J (z v - z w) i j * y w j := fun w => by
        unfold PM co
        dsimp only
        by_cases h : v = w
        · subst h
          rw [ite_eq_left rfl, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ite_eq_left rfl]; ring
        · rw [ite_eq_right h, zero_sub, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ite_eq_right h]; ring
      rw [Finset.sum_congr rfl fun w _ => a2 w, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _), mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by unfold co; ring
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by unfold co; ring
    rw [Finset.sum_congr rfl fun i _ => a1 i, Finset.sum_sub_distrib]
    simp only [hq, hr, bf]
    congr 1
    · rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
      rw [Finset.sum_comm]
    · exact Finset.sum_comm
  have e2 : S.pf J z y = 1 / 2 * ∑ v, ∑ w, (q v w + q w v - 2 * r v w) := by
    unfold pf
    congr 1
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [bf_sub_sub (S.QJ_symm J _)]
    simp only [hq, hr]
    rw [← S.QJ_even J (z w - z v), neg_sub]
  have e3 : ∑ v, ∑ w, q w v = ∑ v, ∑ w, q v w := Finset.sum_comm
  rw [e1, e2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e3]; ring

lemma PM_symm (J : ℝ) (z : κ → Site) : (S.PM J z)ᵀ = S.PM J z := by
  have hs : ∀ w i j, S.QJ J w i j = S.QJ J w j i := fun w i j => congrFun (congrFun (S.QJ_symm J w) j) i
  ext p q
  rw [transpose_apply]
  unfold PM
  rw [← S.QJ_even J (z q.1 - z p.1), neg_sub, hs _ q.2 p.2]
  congr 1
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
    exact Finset.sum_congr rfl fun u _ => hs _ _ _
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

lemma pf_nonneg (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (J : ℝ) {z : κ → Site} (hz : Function.Injective z)
    (y : κ → Plane) : 0 ≤ S.pf J z y := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_)
  by_cases h : v = w
  · subst h; simp [bf]
  · exact S.QJ_nonneg hn hm hℓ J _ (sub_ne_zero.mpr fun h' => h (hz h')) _ |>.trans_eq (bf_dot _ _).symm

/-- The matrix of the pair terms on the inner sites. -/
lemma PM_block (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (J : ℝ) {z : κ → Site} (hz : Function.Injective z) {p q : κ}
    (hcov : ∀ d, S.QJ J d ≠ 0 → ∃ u, z u = z p - d) (i j : Fin 2) :
    S.PM J z (p, i) (q, j) = lap (S.QJ J) (z p - z q) i j := by
  unfold PM
  dsimp only
  by_cases h : p = q
  · subst h
    rw [ite_eq_left rfl, sub_self, lap_zero]
    have h1 : Function.Injective fun u => z p - z u := fun a b hab => hz (sub_right_injective hab)
    have h2 : (Function.support fun d => S.QJ J d i j) ⊆ Set.range fun u => z p - z u := fun d hd => by
      obtain ⟨u, hu⟩ := hcov d fun h0 => hd (by change S.QJ J d i j = 0; rw [h0]; rfl)
      exact ⟨u, by change z p - z u = d; rw [hu]; abel⟩
    have h3 := h1.tsum_eq h2
    rw [tsum_fintype] at h3
    have hsum : Summable fun d => S.QJ J d i j := summable_of_nz (S.summable_QJ hn hm hℓ J i j).of_abs
    rw [h3, Local.tsum_split_zero hsum]; ring
  · rw [ite_eq_right h, lap_ne _ (sub_ne_zero.mpr fun h' => h (hz h')), Matrix.neg_apply, zero_sub]

/-! ### The whole form -/

/-- The matrix of the form of a square. -/
noncomputable def TM (G : Ker) (J : ℝ) (z : κ → Site) (D : Set Plane) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ :=
  S.PM J z + GM G ℓ z D

lemma TM_symm (G : Ker) (J : ℝ) (z : κ → Site) (D : Set Plane) : (S.TM G J z D)ᵀ = S.TM G J z D := by
  unfold TM
  rw [transpose_add, S.PM_symm]
  congr 1
  ext p q
  rw [transpose_apply]
  unfold GM
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

lemma TM_quad {G : Ker} (hr : G.Rapid) (J : ℝ) (z : κ → Site) (D : Set Plane) (y : κ → Plane) :
    co y ⬝ᵥ S.TM G J z D *ᵥ co y =
      S.pf J z y + ∫ x in D, (∑ v, G.dF (x - triPoint ℓ (z v)) (y v)) ^ 2 := by
  unfold TM
  rw [add_mulVec, dotProduct_add, S.PM_quad, GM_quad hr]
  simp_rw [sum_dF G ℓ z]

lemma TM_nonneg (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {G : Ker} (hr : G.Rapid) (J : ℝ) {z : κ → Site}
    (hz : Function.Injective z) (D : Set Plane) (u : κ × Fin 2 → ℝ) : 0 ≤ u ⬝ᵥ S.TM G J z D *ᵥ u := by
  have h := S.TM_quad hr J z D fun v => (WithLp.toLp 2 fun i => u (v, i) : Plane)
  have e : co (fun v => (WithLp.toLp 2 fun i => u (v, i) : Plane)) = u := rfl
  rw [e] at h
  rw [h]
  exact add_nonneg (S.pf_nonneg hn hm hℓ J hz _) (integral_nonneg fun x => sq_nonneg _)

end

/-- **Lower bound for the form on the inner sites.** -/
theorem TM_lower (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {G : Ker} (hr : G.Rapid) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J : ℝ) {κ : Type} [Fintype κ] [DecidableEq κ] {z : κ → Site}, Function.Injective z →
    ∀ (s : κ → Prop) [DecidablePred s] {D : Set Plane} {b : ℝ}, MeasurableSet D → 0 ≤ b →
    (∀ v, s v → ∀ d, S.QJ J d ≠ 0 → ∃ u, z u = z v - d) →
    (∀ x ∉ D, ∀ v, s v → b ≤ ‖x - triPoint ℓ (z v)‖) → ∀ u : {i // s i} × Fin 2 → ℝ,
      u ⬝ᵥ tmz (S.MJ G J) (fun v : {i // s i} => z v.1) *ᵥ u ≤ ex s u ⬝ᵥ S.TM G J z D *ᵥ ex s u +
        C * ((1 + b) ^ 60)⁻¹ * Fintype.card {i // s i} * (u ⬝ᵥ u) := by
  obtain ⟨C, hC, htail⟩ := tail_quad hr
  refine ⟨C, hC, fun J κ _ _ z hz s _ D b hD hb hcov hfar u => ?_⟩
  set z' : {i // s i} → Site := fun v => z v.1 with hz'
  have e1 : u ⬝ᵥ tmz (S.MJ G J) z' *ᵥ u = u ⬝ᵥ tmz (lap (S.QJ J)) z' *ᵥ u +
      u ⬝ᵥ tmz (hK G.sqr ℓ) z' *ᵥ u := by
    rw [← dotProduct_add, ← add_mulVec]; rfl
  have e2 : ex s u ⬝ᵥ S.PM J z *ᵥ ex s u = u ⬝ᵥ tmz (lap (S.QJ J)) z' *ᵥ u := by
    rw [ex_dot]
    congr 1
    funext p
    change ∑ q, S.PM J z (p.1.1, p.2) q * ex s u q = ∑ q, lap (S.QJ J) (z' p.1 - z' q.1) p.2 q.2 * u q
    have := ex_dot s u fun q => S.PM J z (p.1.1, p.2) q
    simp only [dotProduct] at this
    rw [Finset.sum_congr rfl fun q _ => mul_comm _ _, this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [S.PM_block hn hm hℓ J hz (hcov p.1.1 p.1.2), mul_comm]
  have e3 : ex s u ⬝ᵥ GM G ℓ z D *ᵥ ex s u = ∫ x in D, (∑ q, u q * G.gf ℓ (z' q.1) q.2 x) ^ 2 := by
    rw [GM_quad hr]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    congr 1
    exact ex_dot s u fun q => G.gf ℓ (z q.1) q.2 x
  have e4 := integral_add_compl hD (integrable_gf_sum hr ℓ z' u)
  rw [GM_univ hr] at e4
  have e5 := htail ℓ z' D b hD hb (fun x hx v => hfar x hx v.1 v.2) u
  unfold TM
  rw [add_mulVec, dotProduct_add, e2, e3, e1]
  linarith

end SPair

/-! ### Labelled sites -/

/-- Transfer of the properties of the truncations to labelled sites. -/
lemma tmz_transfer {κ : Type} [Fintype κ] [DecidableEq κ] {z : κ → Site} (hz : Function.Injective z)
    {M : Site → Matrix (Fin 2) (Fin 2) ℝ} {c L : ℝ}
    (h1 : ∀ A : Finset Site, (tm M A).PosDef ∧ A.card * L ≤ Real.log (tm M A).det)
    (h2 : ∀ (A : Finset Site) (K : ℕ), (∀ v ∈ A, v + ((K : ℤ), 0) ∉ A) → ∀ u : A × Fin 2 → ℝ,
      c * (u ⬝ᵥ u) ≤ (K : ℝ) ^ 2 * (u ⬝ᵥ tm M A *ᵥ u)) :
    (tmz M z).PosDef ∧ Fintype.card κ * L ≤ Real.log (tmz M z).det ∧
      ∀ K : ℕ, (∀ v w, z w ≠ z v + ((K : ℤ), 0)) → ∀ u : κ × Fin 2 → ℝ,
        c * (u ⬝ᵥ u) ≤ (K : ℝ) ^ 2 * (u ⬝ᵥ tmz M z *ᵥ u) := by
  classical
  set A : Finset Site := Finset.univ.image z with hA
  have hmem : ∀ v, z v ∈ A := fun v => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  set e : κ ≃ A := Equiv.ofBijective (fun v => ⟨z v, hmem v⟩) ⟨fun v w h => hz (congrArg Subtype.val h),
    fun a => by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp a.2
      exact ⟨v, Subtype.ext hv⟩⟩ with he
  set e' : κ × Fin 2 ≃ A × Fin 2 := Equiv.prodCongr e (Equiv.refl _) with he'
  have hT : tmz M z = (tm M A).submatrix e' e' := rfl
  have hcard : A.card = Fintype.card κ := by
    rw [hA, Finset.card_image_of_injective _ hz, Finset.card_univ]
  refine ⟨?_, ?_, fun K hK u => ?_⟩
  · rw [hT]; exact (h1 A).1.submatrix e'.injective
  · rw [hT, det_submatrix_equiv_self, ← hcard]; exact (h1 A).2
  · have h := h2 A K (fun v hv hv' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a', -, ha'⟩ := Finset.mem_image.mp hv'
      exact hK a a' ha') (u ∘ e'.symm)
    have g1 : (u ∘ e'.symm) ⬝ᵥ (u ∘ e'.symm) = u ⬝ᵥ u := by
      simp only [dotProduct, Function.comp]
      exact Equiv.sum_comp e'.symm fun p => u p * u p
    have g2 : (u ∘ e'.symm) ⬝ᵥ tm M A *ᵥ (u ∘ e'.symm) = u ⬝ᵥ tmz M z *ᵥ u := by
      simp only [dotProduct, mulVec, Function.comp]
      rw [← Equiv.sum_comp e']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp e']
      simp only [Equiv.symm_apply_apply]
      rfl
    rwa [g1, g2] at h

end LJ.Low
