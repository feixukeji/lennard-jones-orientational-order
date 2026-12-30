import LJLow.Root
import LJLow.Szego

/-!
# Harmonic matrices

`dynK m n ℓ` is the kernel of the dynamical matrix.  For a smooth square root `G` of the Fourier term
and a range `J`, `S.MJ G J` is the kernel of the approximation from below which is used for squares.  The
main result `exists_harm` gives `G` and `J` such that the Dirichlet determinants of `S.MJ G J` are at least
`exp (|A| (∫ log det D - η))`, together with a Poincaré inequality.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped Real ContDiff

namespace LJ.Low

open LJ

/-! ### Comparison of determinants -/

lemma dot_quad (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, x i * x j * M i j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bf_dot (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    bf M (WithLp.toLp 2 x) (WithLp.toLp 2 x) = x ⬝ᵥ M *ᵥ x := by
  rw [dot_quad]; rfl

lemma norm_toLp_sq (x : Fin 2 → ℝ) : ‖(WithLp.toLp 2 x : Plane)‖ ^ 2 = x ⬝ᵥ x := by
  rw [norm_two]; simp [dotProduct, Fin.sum_univ_two, pow_two]

lemma log_det_diff {D P : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.PosDef) (hP : P.PosDef) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : Fin 2 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ P *ᵥ x) (hX : ∀ x : Fin 2 → ℝ, x ⬝ᵥ P *ᵥ x ≤ x ⬝ᵥ D *ᵥ x) :
    Real.log D.det ≤ Real.log P.det + (D.trace - P.trace) / c := by
  obtain ⟨l, ψ, hl, hdet, h1, h2, h3⟩ := exists_eig hP
  have a := jensen_pt hl h2 hD (1 : Matrix (Fin 2) (Fin 2) ℝ) (s := 1) (by simp)
  simp only [one_mulVec, one_mul, h1, mul_one] at a
  have hlc : ∀ i, c ≤ l i := fun i => by
    have := h (ψ i)
    rwa [h3, dotProduct_smul, h1, smul_eq_mul, mul_one, mul_one] at this
  have hP' : ∀ i, ψ i ⬝ᵥ P *ᵥ ψ i = l i := fun i => by
    rw [h3, dotProduct_smul, h1, smul_eq_mul, mul_one]
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ∑ a, ψ a ⬝ᵥ M *ᵥ ψ a = M.trace := fun M => by
    have e : ∀ i j, ∑ a, ψ a i * ψ a j = if i = j then 1 else 0 := fun i j => by
      have := h2 (Pi.single i 1) (Pi.single j 1)
      simpa [Pi.single_apply, eq_comm] using this
    simp_rw [dot_quad]
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, e]
    simp
  have b : ∀ i, Real.log (l i) - 1 + ψ i ⬝ᵥ D *ᵥ ψ i / l i ≤
      Real.log (l i) + (ψ i ⬝ᵥ D *ᵥ ψ i - ψ i ⬝ᵥ P *ᵥ ψ i) / c := fun i => by
    have b1 : ψ i ⬝ᵥ D *ᵥ ψ i / l i = 1 + (ψ i ⬝ᵥ D *ᵥ ψ i - ψ i ⬝ᵥ P *ᵥ ψ i) / l i := by
      have := (hl i).ne'
      rw [hP']; field_simp; ring
    have b2 : (ψ i ⬝ᵥ D *ᵥ ψ i - ψ i ⬝ᵥ P *ᵥ ψ i) / l i ≤ (ψ i ⬝ᵥ D *ᵥ ψ i - ψ i ⬝ᵥ P *ᵥ ψ i) / c :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (hX _)) hc (hlc i)
    linarith
  refine a.trans ((Finset.sum_le_sum fun i _ => b i).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, htr, htr, hdet,
    Real.log_prod fun i _ => (hl i).ne']

/-! ### Laplacians -/

lemma hasSum_quad {ι : Type*} {B : ι → Matrix (Fin 2) (Fin 2) ℝ} {T : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, HasSum (fun p => B p i j) (T i j)) (x : Fin 2 → ℝ) :
    HasSum (fun p => x ⬝ᵥ B p *ᵥ x) (x ⬝ᵥ T *ᵥ x) := by
  simp_rw [dot_quad]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => (h i j).mul_left _

/-- The kernel of the form `½ ∑ A (v - w) (u_v - u_w)²`. -/
noncomputable def lap (A : Site → Matrix (Fin 2) (Fin 2) ℝ) : Site → Matrix (Fin 2) (Fin 2) ℝ :=
  fun z => if z = 0 then Matrix.of fun i j => ∑' p : NZ, A p.1 i j else -A z

lemma lap_zero (A : Site → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    lap A 0 i j = ∑' p : NZ, A p.1 i j := by unfold lap; rw [ite_eq_left rfl]; rfl

lemma lap_ne (A : Site → Matrix (Fin 2) (Fin 2) ℝ) {z : Site} (hz : z ≠ 0) : lap A z = -A z := by
  unfold lap; rw [ite_eq_right hz]

lemma lap_even {A : Site → Matrix (Fin 2) (Fin 2) ℝ} (he : ∀ z, A (-z) = A z) (z : Site) :
    lap A (-z) = lap A z := by
  by_cases h : z = 0
  · subst h; rw [neg_zero]
  · rw [lap_ne A h, lap_ne A (neg_ne_zero.mpr h), he]

lemma lap_symm {A : Site → Matrix (Fin 2) (Fin 2) ℝ} (hs : ∀ z, (A z)ᵀ = A z) (z : Site) :
    (lap A z)ᵀ = lap A z := by
  by_cases h : z = 0
  · subst h
    ext i j
    rw [transpose_apply, lap_zero, lap_zero]
    refine tsum_congr fun p => ?_
    have := congrFun (congrFun (hs p.1) i) j
    rwa [transpose_apply] at this
  · rw [lap_ne A h, transpose_neg, hs]

section

variable {A : Site → Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, Summable fun p : NZ => |A p.1 i j|)

include hA

lemma summable_lap (i j : Fin 2) : Summable fun z => |lap A z i j| := by
  refine summable_of_nz ((hA i j).congr fun p => ?_)
  rw [lap_ne A p.2, Matrix.neg_apply, abs_neg]

lemma symb_lap (k : ℝ × ℝ) (i j : Fin 2) :
    HasSum (fun p : NZ => ((1 - Real.cos (dotS p.1 k)) • A p.1) i j) (symb (lap A) k i j) := by
  have h1 := summable_symb (summable_lap hA) i j k
  have h2 : symb (lap A) k i j = lap A 0 i j * Real.cos (dotS 0 k) +
      ∑' p : NZ, lap A p.1 i j * Real.cos (dotS p.1 k) := Local.tsum_split_zero h1
  have h3 : Summable fun p : NZ => A p.1 i j := (hA i j).of_abs
  have h4 : Summable fun p : NZ => lap A p.1 i j * Real.cos (dotS p.1 k) := h1.subtype _
  rw [h2, dotS_zero, Real.cos_zero, mul_one, lap_zero]
  convert h3.hasSum.add h4.hasSum using 2 with p
  rw [lap_ne A p.2, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring

lemma symb_lap_quad (k : ℝ × ℝ) (x : Fin 2 → ℝ) :
    HasSum (fun p : NZ => (1 - Real.cos (dotS p.1 k)) * (x ⬝ᵥ A p.1 *ᵥ x)) (x ⬝ᵥ symb (lap A) k *ᵥ x) := by
  have := hasSum_quad (B := fun p : NZ => (1 - Real.cos (dotS p.1 k)) • A p.1) (symb_lap hA k) x
  simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using this

lemma symb_lap_nonneg (h0 : ∀ z, z ≠ 0 → ∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ A z *ᵥ x) (k : ℝ × ℝ)
    (x : Fin 2 → ℝ) : 0 ≤ x ⬝ᵥ symb (lap A) k *ᵥ x :=
  (symb_lap_quad hA k x).nonneg fun p =>
    mul_nonneg (by linarith [Real.cos_le_one (dotS p.1 k)]) (h0 _ p.2 x)

end

lemma symb_add {M N : Site → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, Summable fun z => |M z i j|)
    (hN : ∀ i j, Summable fun z => |N z i j|) (k : ℝ × ℝ) :
    symb (fun z => M z + N z) k = symb M k + symb N k := by
  ext i j
  rw [Matrix.add_apply]
  unfold symb
  rw [← (summable_symb hM i j k).tsum_add (summable_symb hN i j k)]
  refine tsum_congr fun z => ?_
  change (M z i j + N z i j) * _ = _
  ring

lemma summable_add' {M N : Site → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, Summable fun z => |M z i j|)
    (hN : ∀ i j, Summable fun z => |N z i j|) (i j : Fin 2) : Summable fun z => |(M z + N z) i j| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => abs_add_le _ _) ((hM i j).add (hN i j))

/-! ### The Fourier part -/

/-- The kernel `-∇²F (v)`. -/
noncomputable def hK (K : Ker) (ℓ : ℝ) : Site → Matrix (Fin 2) (Fin 2) ℝ := fun z => -K.ddF (triPoint ℓ z)

lemma hK_even (K : Ker) (ℓ : ℝ) (z : Site) : hK K ℓ (-z) = hK K ℓ z := by
  unfold hK; rw [Local.triPoint_neg, Ker.ddF_neg]

lemma hK_symm (K : Ker) (ℓ : ℝ) (z : Site) : (hK K ℓ z)ᵀ = hK K ℓ z := by
  unfold hK; rw [transpose_neg, Ker.ddF_symm]

lemma hK_integral (K : Ker) (ℓ : ℝ) (F : Finset Site) (x : F × Fin 2 → ℝ) :
    x ⬝ᵥ tm (hK K ℓ) F *ᵥ x = ∫ ξ, K.k ξ *
      ((∑ p, x p * (2 * π * ξ p.2) * Real.cos (2 * π * inner ℝ (triPoint ℓ p.1.1) ξ)) ^ 2 +
        (∑ p, x p * (2 * π * ξ p.2) * Real.sin (2 * π * inner ℝ (triPoint ℓ p.1.1) ξ)) ^ 2) := by
  have e1 : ∀ ξ : Plane, K.k ξ *
    ((∑ p, x p * (2 * π * ξ p.2) * Real.cos (2 * π * inner ℝ (triPoint ℓ p.1.1) ξ)) ^ 2 +
      (∑ p, x p * (2 * π * ξ p.2) * Real.sin (2 * π * inner ℝ (triPoint ℓ p.1.1) ξ)) ^ 2) =
      ∑ p, ∑ q, x p * x q * (K.k ξ * ((2 * π) ^ 2 * (ξ p.2 * ξ q.2) *
        Real.cos (2 * π * inner ℝ (triPoint ℓ (p.1.1 - q.1.1)) ξ))) := fun ξ => by
    rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [triPoint_sub', inner_sub_left, mul_sub, Real.cos_sub]; ring
  simp_rw [e1]
  have hi : ∀ p q : F × Fin 2, Integrable fun ξ => x p * x q * (K.k ξ * ((2 * π) ^ 2 * (ξ p.2 * ξ q.2) *
      Real.cos (2 * π * inner ℝ (triPoint ℓ (p.1.1 - q.1.1)) ξ))) := fun p q =>
    (K.integrable_dd _ _ _).const_mul _
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hi p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, tm, hK, Matrix.neg_apply, Ker.ddF]; ring

lemma hK_nonneg (K : Ker) (hk : ∀ ξ, 0 ≤ K.k ξ) (ℓ : ℝ) (F : Finset Site) (x : F × Fin 2 → ℝ) :
    0 ≤ x ⬝ᵥ tm (hK K ℓ) F *ᵥ x := by
  rw [hK_integral]
  exact integral_nonneg fun ξ => mul_nonneg (hk ξ) (by positivity)

/-- Decay of the Hessian of a rapidly decaying function. -/
lemma Ker.Rapid.ddF_le {G : Ker} (h : G.Rapid) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j,
    |G.ddF x i j| ≤ C * dcy (3 : ℕ) x := by
  obtain ⟨C, hC, h1⟩ := h 3
  obtain ⟨C', hC', h2⟩ := G.taylor
  have key : ∀ x ζ : Plane, ‖ζ‖ ≤ 2 → |bf (G.ddF x) ζ ζ| ≤ 2 * C * dcy (3 : ℕ) x * 4 := fun x ζ hζ => by
    have a : ∀ t, 0 < t → t ≤ (1 / 2 : ℝ) →
        |bf (G.ddF x) ζ ζ| / 2 - C * dcy (3 : ℕ) x * ‖ζ‖ ^ 2 ≤ C' * ‖ζ‖ ^ 3 * t := fun t ht ht1 => by
      have hs : ‖t • ζ‖ = t * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      have b1 := (h1 x).2.2 (t • ζ) (by rw [hs]; nlinarith [norm_nonneg ζ])
      have b2 := h2 x (t • ζ)
      rw [bf_smul, hs] at b2
      rw [hs] at b1
      have b3 : t ^ 2 * (|bf (G.ddF x) ζ ζ| / 2) ≤ C * dcy (3 : ℕ) x * (t * ‖ζ‖) ^ 2 + C' * (t * ‖ζ‖) ^ 3 := by
        have e : t ^ 2 * (|bf (G.ddF x) ζ ζ| / 2) = |t ^ 2 * bf (G.ddF x) ζ ζ / 2| := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        have e2 : t ^ 2 * bf (G.ddF x) ζ ζ / 2 = (G.F (x + t • ζ) - G.F x - G.dF x (t • ζ)) -
          (G.F (x + t • ζ) - G.F x - G.dF x (t • ζ) - t ^ 2 * bf (G.ddF x) ζ ζ / 2) := by ring
        rw [e, e2]
        exact (abs_sub _ _).trans (add_le_add b1 b2)
      have b4 : t ^ 2 * (|bf (G.ddF x) ζ ζ| / 2 - C * dcy (3 : ℕ) x * ‖ζ‖ ^ 2) ≤
          t ^ 2 * (C' * ‖ζ‖ ^ 3 * t) := by nlinarith
      exact le_of_mul_le_mul_left b4 (by positivity)
    have c1 := le_zero_of_small (by norm_num) a
    have c2 : ‖ζ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ζ]
    have c3 : 0 ≤ C * dcy (3 : ℕ) x := mul_nonneg hC (dcy_pos _ _).le
    have c4 := mul_le_mul_of_nonneg_left c2 c3
    have c5 : 2 * C * dcy (3 : ℕ) x * 4 = 2 * (C * dcy (3 : ℕ) x * 4) := by ring
    rw [c5]
    generalize C * dcy ((3 : ℕ) : ℝ) x = E at *
    linarith
  refine ⟨2 * C * 4 * 2, by positivity, fun x i j => ?_⟩
  have hs' : G.ddF x 1 0 = G.ddF x 0 1 := congrFun (congrFun (G.ddF_symm x) 0) 1
  have n0 : ‖(!₂[1, 0] : Plane)‖ ≤ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp ?_
    rw [norm_two]; norm_num
  have n1 : ‖(!₂[0, 1] : Plane)‖ ≤ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp ?_
    rw [norm_two]; norm_num
  have n2 : ‖(!₂[1, 1] : Plane)‖ ≤ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp ?_
    rw [norm_two]; norm_num
  have a := key x _ n0
  have b := key x _ n1
  have c := key x _ n2
  simp only [bf_eq, hs', Matrix.cons_val_zero, Matrix.cons_val_one] at a b c
  norm_num at a b c
  have hd : 0 ≤ C * dcy (3 : ℕ) x := mul_nonneg hC (dcy_pos _ _).le
  norm_num at hd ⊢
  rw [abs_le] at a b c ⊢
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hs'] <;> constructor <;> linarith

lemma summable_hK {G : Ker} (h : G.Rapid) {ℓ : ℝ} (hℓ : 0 < ℓ) (i j : Fin 2) :
    Summable fun z => |hK G ℓ z i j| := by
  obtain ⟨C, hC, h1⟩ := h.ddF_le
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
    ((summable_dcy_zero hℓ (r := (3 : ℕ)) (by norm_num)).mul_left C)
  rw [hK, Matrix.neg_apply, abs_neg]
  exact h1 _ i j

/-- The kernel `K - G²`. -/
noncomputable def Ker.dif (K G : Ker) (h : ∀ ξ, G.k ξ ^ 2 ≤ K.k ξ) : Ker where
  k ξ := K.k ξ - G.k ξ ^ 2
  cont := K.cont.sub (G.cont.pow 2)
  rad ξ η e := by rw [K.rad ξ η e, G.rad ξ η e]
  C := K.C
  c := K.c
  c_pos := K.c_pos
  bound ξ := by
    refine le_trans ?_ (K.bound ξ)
    rw [abs_of_nonneg (sub_nonneg.mpr (h ξ)), abs_of_nonneg ((sq_nonneg _).trans (h ξ))]
    linarith [sq_nonneg (G.k ξ)]

lemma Ker.dif_ddF (K G : Ker) (h : ∀ ξ, G.k ξ ^ 2 ≤ K.k ξ) (x : Plane) :
    (K.dif G h).ddF x = K.ddF x - G.sqr.ddF x := by
  ext i j
  rw [Matrix.sub_apply]
  unfold ddF
  rw [← neg_sub', neg_inj, ← integral_sub (K.integrable_dd x i j) (G.sqr.integrable_dd x i j)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change (K.k ξ - G.k ξ ^ 2) * _ = K.k ξ * _ - G.k ξ ^ 2 * _
  ring

lemma Ker.trace_ddF (K : Ker) : -(K.ddF 0).trace = (2 * π) ^ 2 * ∫ ξ, K.k ξ * ‖ξ‖ ^ 2 := by
  have e : ∀ i, K.ddF 0 i i = -∫ ξ, K.k ξ * ((2 * π) ^ 2 * (ξ i * ξ i)) := fun i => by
    unfold ddF
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [inner_zero_left, mul_zero, Real.cos_zero, mul_one]
  have hi : ∀ i, Integrable fun ξ => K.k ξ * ((2 * π) ^ 2 * (ξ i * ξ i)) := fun i => by
    have := K.integrable_dd 0 i i
    simpa using this
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, e, e, ← neg_add, neg_neg,
    ← integral_add (hi 0) (hi 1), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [norm_two]; ring

/-! ### The dynamical matrix -/

/-- The kernel of the dynamical matrix. -/
noncomputable def dynK (m n ℓ : ℝ) : Site → Matrix (Fin 2) (Fin 2) ℝ :=
  lap fun z => HV m n (triPoint ℓ z)

/-- The mean of `log det` of the dynamical matrix. -/
noncomputable def ldD (m n ℓ : ℝ) : ℝ := ∫ k, Real.log (symb (dynK m n ℓ) k).det ∂μ₂

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The Hessian of `w` up to the distance `J`. -/
noncomputable def QJ (J : ℝ) : Site → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
  if ‖triPoint ℓ z‖ ≤ J then S.Q (triPoint ℓ z) else 0

/-- The approximation of the dynamical matrix. -/
noncomputable def MJ (G : Ker) (J : ℝ) : Site → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
  lap (S.QJ J) z + hK G.sqr ℓ z

/-- The remainder. -/
noncomputable def RJ (G : Ker) (h : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (J : ℝ) :
    Site → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
  lap (fun z => S.Q (triPoint ℓ z) - S.QJ J z) z + hK (S.K.dif G h) ℓ z

lemma QJ_even (J : ℝ) (z : Site) : S.QJ J (-z) = S.QJ J z := by
  unfold QJ; rw [Local.triPoint_neg, norm_neg, Q_neg]

lemma QJ_symm (J : ℝ) (z : Site) : (S.QJ J z)ᵀ = S.QJ J z := by
  unfold QJ; split_ifs
  · exact S.Q_symm _
  · exact transpose_zero

lemma MJ_even (G : Ker) (J : ℝ) (z : Site) : S.MJ G J (-z) = S.MJ G J z := by
  unfold MJ; rw [lap_even (S.QJ_even J), hK_even]

lemma MJ_symm (G : Ker) (J : ℝ) (z : Site) : (S.MJ G J z)ᵀ = S.MJ G J z := by
  unfold MJ; rw [transpose_add, lap_symm (S.QJ_symm J), hK_symm]

omit S in
lemma dynK_even (m n ℓ : ℝ) (z : Site) : dynK m n ℓ (-z) = dynK m n ℓ z :=
  lap_even (fun z => by rw [Local.triPoint_neg, HV_neg]) z

omit S in
lemma dynK_symm (m n ℓ : ℝ) (z : Site) : (dynK m n ℓ z)ᵀ = dynK m n ℓ z :=
  lap_symm (fun z => HV_symm _ _ _) z

section

variable (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

include hn hm hℓ

lemma Q_nonneg' (z : Site) (hz : z ≠ 0) (x : Fin 2 → ℝ) : 0 ≤ x ⬝ᵥ S.Q (triPoint ℓ z) *ᵥ x := by
  rw [← bf_dot]; exact S.Q_nonneg hn hm hℓ hz _

lemma summable_QJ (J : ℝ) (i j : Fin 2) : Summable fun p : NZ => |S.QJ J p.1 i j| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => by
    unfold QJ; split_ifs
    · exact le_rfl
    · simp) (S.summable_Q hn hm hℓ i j)

lemma summable_QR (J : ℝ) (i j : Fin 2) :
    Summable fun p : NZ => |(S.Q (triPoint ℓ p.1) - S.QJ J p.1) i j| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => by
    unfold QJ; split_ifs
    · simp
    · rw [sub_zero]) (S.summable_Q hn hm hℓ i j)

lemma QJ_nonneg (J : ℝ) (z : Site) (hz : z ≠ 0) (x : Fin 2 → ℝ) : 0 ≤ x ⬝ᵥ S.QJ J z *ᵥ x := by
  unfold QJ; split_ifs
  · exact S.Q_nonneg' hn hm hℓ z hz x
  · simp

lemma QR_nonneg (J : ℝ) (z : Site) (hz : z ≠ 0) (x : Fin 2 → ℝ) :
    0 ≤ x ⬝ᵥ (S.Q (triPoint ℓ z) - S.QJ J z) *ᵥ x := by
  unfold QJ; split_ifs
  · simp
  · rw [sub_zero]; exact S.Q_nonneg' hn hm hℓ z hz x

omit S in
lemma summable_dynK (i j : Fin 2) : Summable fun z => |dynK m n ℓ z i j| :=
  summable_lap (A := fun z => HV m n (triPoint ℓ z)) (fun i j => summable_HV hn hm hℓ i j) i j

lemma summable_MJ {G : Ker} (hG : G.sqr.Rapid) (J : ℝ) (i j : Fin 2) :
    Summable fun z => |S.MJ G J z i j| :=
  summable_add' (summable_lap (S.summable_QJ hn hm hℓ J)) (summable_hK hG hℓ) i j

lemma summable_hKK (i j : Fin 2) : Summable fun z => |hK S.K ℓ z i j| := by
  refine (S.summable_ddF hn hm hℓ i j).abs.congr fun z => ?_
  rw [hK, Matrix.neg_apply, abs_neg]

lemma summable_hKR {G : Ker} (h : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (hG : G.sqr.Rapid) (i j : Fin 2) :
    Summable fun z => |hK (S.K.dif G h) ℓ z i j| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
    ((S.summable_hKK hn hm hℓ i j).add (summable_hK hG hℓ i j))
  rw [hK, hK, hK, Ker.dif_ddF, Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply, Matrix.sub_apply,
    abs_neg, abs_neg, abs_neg]
  exact abs_sub _ _

lemma summable_RJ {G : Ker} (h : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (hG : G.sqr.Rapid) (J : ℝ) (i j : Fin 2) :
    Summable fun z => |S.RJ G h J z i j| :=
  summable_add' (summable_lap (A := fun z => S.Q (triPoint ℓ z) - S.QJ J z) (S.summable_QR hn hm hℓ J))
    (S.summable_hKR hn hm hℓ h hG) i j

/-- The decomposition of the dynamical matrix. -/
theorem dynK_eq {G : Ker} (h : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (J : ℝ) :
    dynK m n ℓ = fun z => S.MJ G J z + S.RJ G h J z := by
  funext z
  ext i j
  unfold MJ RJ dynK hK
  rw [Ker.dif_ddF]
  by_cases hz : z = 0
  · subst hz
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, lap_zero]
    have h1 := Local.tsum_split_zero (S.summable_ddF hn hm hℓ i j)
    rw [S.sum_ddF hn hm hℓ] at h1
    have h2 : ∑' p : NZ, HV m n (triPoint ℓ p.1) i j =
        ∑' p : NZ, S.QJ J p.1 i j + ∑' p : NZ, (S.Q (triPoint ℓ p.1) i j - S.QJ J p.1 i j) +
          ∑' p : NZ, S.K.ddF (triPoint ℓ p.1) i j := by
      have s1 := (S.summable_QJ hn hm hℓ J i j).of_abs
      have s2 := (S.summable_QR hn hm hℓ J i j).of_abs
      have s3 : Summable fun p : NZ => S.K.ddF (triPoint ℓ p.1) i j :=
        (S.summable_ddF hn hm hℓ i j).subtype _
      simp only [Matrix.sub_apply] at s2
      rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3]
      refine tsum_congr fun p => ?_
      simp only [Q, Matrix.sub_apply]; ring
    rw [h2]; linarith
  · rw [lap_ne _ hz, lap_ne _ hz, lap_ne _ hz]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Q]; ring

lemma symb_RJ_nonneg {G : Ker} (h : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (hG : G.sqr.Rapid) (J : ℝ) (k : ℝ × ℝ)
    (x : Fin 2 → ℝ) : 0 ≤ x ⬝ᵥ symb (S.RJ G h J) k *ᵥ x := by
  have e : symb (S.RJ G h J) k = _ := symb_add (summable_lap (A := fun z => S.Q (triPoint ℓ z) - S.QJ J z)
    (S.summable_QR hn hm hℓ J)) (S.summable_hKR hn hm hℓ h hG) k
  rw [e, add_mulVec, dotProduct_add]
  exact add_nonneg (symb_lap_nonneg (A := fun z => S.Q (triPoint ℓ z) - S.QJ J z)
    (S.summable_QR hn hm hℓ J) (S.QR_nonneg hn hm hℓ J) k x)
    (symb_nonneg (S.summable_hKR hn hm hℓ h hG)
      (hK_nonneg _ (fun ξ => sub_nonneg.mpr (h ξ)) ℓ) k x)

end

end SPair

/-! ### The lower bound for the symbol -/

lemma tri_two {α β γ : ℝ} (a0 : 0 ≤ α) (b0 : 0 ≤ β) (h1 : α ≤ β + γ) (h2 : β ≤ α + γ) {M : ℝ}
    (hM : M = max α β) : (M / 2 ≤ α ∧ M / 2 ≤ β) ∨ (M / 2 ≤ α ∧ M / 2 ≤ γ) ∨ (M / 2 ≤ β ∧ M / 2 ≤ γ) := by
  rcases le_total α β with h | h
  · rw [max_eq_right h] at hM; subst hM
    by_cases h4 : M / 2 ≤ α
    · left; constructor <;> linarith
    · right; right; constructor <;> linarith [not_le.mp h4]
  · rw [max_eq_left h] at hM; subst hM
    by_cases h4 : M / 2 ≤ β
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith [not_le.mp h4]

lemma tri_ineq {α β γ X Y Z : ℝ} (a0 : 0 ≤ α) (b0 : 0 ≤ β) (x0 : 0 ≤ X) (y0 : 0 ≤ Y)
    (h1 : α ≤ β + γ) (h2 : β ≤ α + γ) (h3 : X ≤ Y + Z) (h4 : Y ≤ X + Z) :
    (α ^ 2 + β ^ 2) * (X ^ 2 + Y ^ 2) ≤ 64 * (α ^ 2 * X ^ 2 + β ^ 2 * Y ^ 2 + γ ^ 2 * Z ^ 2) := by
  set M := max α β with hM
  set N := max X Y with hN
  have m0 : 0 ≤ M := a0.trans (le_max_left _ _)
  have n0 : 0 ≤ N := x0.trans (le_max_left _ _)
  have e1 : α ^ 2 + β ^ 2 ≤ 2 * M ^ 2 := by
    have := pow_le_pow_left₀ a0 (le_max_left α β) 2
    have := pow_le_pow_left₀ b0 (le_max_right α β) 2
    linarith
  have e2 : X ^ 2 + Y ^ 2 ≤ 2 * N ^ 2 := by
    have := pow_le_pow_left₀ x0 (le_max_left X Y) 2
    have := pow_le_pow_left₀ y0 (le_max_right X Y) 2
    linarith
  have e3 : (α ^ 2 + β ^ 2) * (X ^ 2 + Y ^ 2) ≤ 2 * M ^ 2 * (2 * N ^ 2) :=
    mul_le_mul e1 e2 (by positivity) (by positivity)
  have key : ∀ s t : ℝ, M / 2 ≤ s → N / 2 ≤ t → M ^ 2 * N ^ 2 ≤ 16 * (s ^ 2 * t ^ 2) := fun s t hs ht => by
    have := pow_le_pow_left₀ (by positivity) hs 2
    have := pow_le_pow_left₀ (by positivity) ht 2
    have := mul_le_mul ‹(M / 2) ^ 2 ≤ s ^ 2› ‹(N / 2) ^ 2 ≤ t ^ 2› (by positivity) (sq_nonneg _)
    nlinarith
  have p1 : 0 ≤ α ^ 2 * X ^ 2 := by positivity
  have p2 : 0 ≤ β ^ 2 * Y ^ 2 := by positivity
  have p3 : 0 ≤ γ ^ 2 * Z ^ 2 := by positivity
  rcases tri_two a0 b0 h1 h2 hM with ⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩ <;>
  rcases tri_two x0 y0 h3 h4 hN with ⟨x, y⟩ | ⟨x, z⟩ | ⟨y, z⟩
  · linarith [key _ _ a x]
  · linarith [key _ _ a x]
  · linarith [key _ _ b y]
  · linarith [key _ _ a x]
  · linarith [key _ _ a x]
  · linarith [key _ _ c z]
  · linarith [key _ _ b y]
  · linarith [key _ _ c z]
  · linarith [key _ _ b y]

lemma one_sub_cos_eq (t : ℝ) : 1 - Real.cos t = 2 * |Real.sin (t / 2)| ^ 2 := by
  rw [sq_abs, Real.sin_sq_eq_half_sub]
  rw [show 2 * (t / 2) = t by ring]; ring

lemma sin_tri (a b : ℝ) : |Real.sin (a + b)| ≤ |Real.sin a| + |Real.sin b| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma trig_lower (a b X Y : ℝ) : (2 - Real.cos a - Real.cos b) * (X ^ 2 + Y ^ 2) ≤
    64 * ((1 - Real.cos a) * X ^ 2 + (1 - Real.cos b) * Y ^ 2 + (1 - Real.cos (a - b)) * (X - Y) ^ 2) := by
  have h1 : |Real.sin (a / 2)| ≤ |Real.sin (b / 2)| + |Real.sin ((a - b) / 2)| := by
    have := sin_tri (b / 2) ((a - b) / 2)
    rwa [show b / 2 + (a - b) / 2 = a / 2 by ring] at this
  have h2 : |Real.sin (b / 2)| ≤ |Real.sin (a / 2)| + |Real.sin ((a - b) / 2)| := by
    have := sin_tri (a / 2) (-((a - b) / 2))
    rwa [show a / 2 + -((a - b) / 2) = b / 2 by ring, Real.sin_neg, abs_neg] at this
  have h3 : |X| ≤ |Y| + |X - Y| := by
    have := abs_add_le Y (X - Y); rwa [add_sub_cancel] at this
  have h4 : |Y| ≤ |X| + |X - Y| := by
    have := abs_sub X (X - Y); rwa [sub_sub_cancel] at this
  have h := tri_ineq (abs_nonneg _) (abs_nonneg _) (abs_nonneg X) (abs_nonneg Y) h1 h2 h3 h4
  have e : 2 - Real.cos a - Real.cos b = 2 * (|Real.sin (a / 2)| ^ 2 + |Real.sin (b / 2)| ^ 2) := by
    linarith [one_sub_cos_eq a, one_sub_cos_eq b]
  rw [e, one_sub_cos_eq a, one_sub_cos_eq b, one_sub_cos_eq (a - b)]
  rw [sq_abs X, sq_abs Y, sq_abs (X - Y)] at h
  linarith

lemma inner_lower {ℓ : ℝ} (ζ : Plane) :
    ℓ ^ 2 * ‖ζ‖ ^ 2 ≤ 4 * ((inner ℝ (triPoint ℓ (1, 0)) ζ) ^ 2 + (inner ℝ (triPoint ℓ (0, 1)) ζ) ^ 2) := by
  rw [inner_two, inner_two, norm_two]
  simp only [triPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : 4 * ((ℓ * (1 + 0 / 2) * ζ 0 + ℓ * (√3 / 2 * 0) * ζ 1) ^ 2 +
      (ℓ * (0 + 1 / 2) * ζ 0 + ℓ * (√3 / 2 * 1) * ζ 1) ^ 2) - ℓ ^ 2 * (ζ 0 ^ 2 + ζ 1 ^ 2) =
      ℓ ^ 2 * (4 * ζ 0 ^ 2 + 2 * √3 * ζ 0 * ζ 1 + (√3 ^ 2 - 1) * ζ 1 ^ 2) := by ring
  have h5 : 0 ≤ 4 * ζ 0 ^ 2 + 2 * √3 * ζ 0 * ζ 1 + (√3 ^ 2 - 1) * ζ 1 ^ 2 := by
    rw [h3]; nlinarith [sq_nonneg (√3 * ζ 0 + ζ 1), sq_nonneg (ζ 0), sq_nonneg (ζ 1)]
  have h6 := mul_nonneg (sq_nonneg ℓ) h5
  linarith

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

section

variable (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

include hn hm hℓ

/-- The lower bound `D_j ≥ c sym`. -/
theorem symb_lower : ∃ c : ℝ, 0 < c ∧ ∀ (G : Ker) (J : ℝ), G.sqr.Rapid → ℓ ≤ J → ∀ (k : ℝ × ℝ)
    (x : Fin 2 → ℝ), c * sym k * (x ⬝ᵥ x) ≤ x ⬝ᵥ symb (S.MJ G J) k *ᵥ x := by
  classical
  obtain ⟨c, hc, h⟩ := S.Q_near hn hm hℓ
  refine ⟨c * ℓ ^ 2 / 512, by positivity, fun G J hG hJ k x => ?_⟩
  have e : symb (S.MJ G J) k = _ :=
    symb_add (summable_lap (S.summable_QJ hn hm hℓ J)) (summable_hK hG hℓ) k
  rw [e, add_mulVec, dotProduct_add]
  have h1 := symb_nonneg (summable_hK hG hℓ) (hK_nonneg G.sqr (fun ξ => sq_nonneg (G.k ξ)) ℓ) k x
  have hs := symb_lap_quad (S.summable_QJ hn hm hℓ J) k x
  set ζ : Plane := WithLp.toLp 2 x with hζ
  have hnn : ∀ p : ℤ × ℤ, p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1 → ‖triPoint ℓ p‖ = ℓ := fun p hp => by
    refine (pow_left_inj₀ (norm_nonneg _) hℓ.le two_ne_zero).mp ?_
    rw [norm_triPoint_sq, hexNat_cast]
    have : (p.1 : ℝ) ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1 := by exact_mod_cast hp
    rw [this, mul_one]
  have ht : ∀ p : ℤ × ℤ, p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1 →
      (1 - Real.cos (dotS p k)) * (c * (inner ℝ (triPoint ℓ p) ζ) ^ 2) ≤
        (1 - Real.cos (dotS p k)) * (x ⬝ᵥ S.QJ J p *ᵥ x) := fun p hp => by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [Real.cos_le_one (dotS p k)])
    have h2 := hnn p hp
    unfold QJ
    rw [ite_eq_left (by rw [h2]; exact hJ), ← bf_dot]
    exact h p ζ h2
  let p1 : NZ := ⟨(1, 0), by decide⟩
  let p2 : NZ := ⟨(0, 1), by decide⟩
  let p3 : NZ := ⟨(1, -1), by decide⟩
  have h2 := hs.summable.sum_le_tsum {p1, p2, p3} fun p _ =>
    mul_nonneg (by linarith [Real.cos_le_one (dotS p.1 k)]) (S.QJ_nonneg hn hm hℓ J p.1 p.2 x)
  rw [hs.tsum_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h2
  have t1 := ht (1, 0) (by norm_num)
  have t2 := ht (0, 1) (by norm_num)
  have t3 := ht (1, -1) (by norm_num)
  have d1 : dotS (1, 0) k = k.1 := by simp [dotS]
  have d2 : dotS (0, 1) k = k.2 := by simp [dotS]
  have d3 : dotS (1, -1) k = k.1 - k.2 := by simp [dotS]; ring
  have i3 : inner ℝ (triPoint ℓ (1, -1)) ζ = inner ℝ (triPoint ℓ (1, 0)) ζ - inner ℝ (triPoint ℓ (0, 1)) ζ := by
    rw [← inner_sub_left, ← triPoint_sub']; rfl
  have t4 := trig_lower k.1 k.2 (inner ℝ (triPoint ℓ (1, 0)) ζ) (inner ℝ (triPoint ℓ (0, 1)) ζ)
  have t5 := inner_lower (ℓ := ℓ) ζ
  rw [d1] at t1
  rw [d2] at t2
  rw [d3, i3] at t3
  have h2' : (1 - Real.cos k.1) * (x ⬝ᵥ S.QJ J (1, 0) *ᵥ x) + ((1 - Real.cos k.2) * (x ⬝ᵥ S.QJ J (0, 1) *ᵥ x) +
      (1 - Real.cos (k.1 - k.2)) * (x ⬝ᵥ S.QJ J (1, -1) *ᵥ x)) ≤ x ⬝ᵥ symb (lap (S.QJ J)) k *ᵥ x := by
    rw [← d3, ← d1, ← d2]; exact h2
  rw [← norm_toLp_sq, ← hζ]
  have hsy : sym k = 2 * (2 - Real.cos k.1 - Real.cos k.2) := by unfold sym; ring
  have hsn := sym_nonneg k
  set X := inner ℝ (triPoint ℓ (1, 0)) ζ
  set Y := inner ℝ (triPoint ℓ (0, 1)) ζ
  have t6 : c * ℓ ^ 2 / 512 * sym k * ‖ζ‖ ^ 2 ≤ c / 128 * (sym k * (X ^ 2 + Y ^ 2)) := by
    have := mul_le_mul_of_nonneg_left t5 (by positivity : 0 ≤ c / 512 * sym k)
    linarith
  have t7 : c / 128 * (sym k * (X ^ 2 + Y ^ 2)) ≤ c * ((1 - Real.cos k.1) * X ^ 2 + (1 - Real.cos k.2) * Y ^ 2 +
      (1 - Real.cos (k.1 - k.2)) * (X - Y) ^ 2) := by
    rw [hsy]
    have := mul_le_mul_of_nonneg_left t4 (by positivity : 0 ≤ c / 64)
    linarith
  linarith

lemma symb_dynK_ge {G : Ker} (h : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (hG : G.sqr.Rapid) (J : ℝ) (k : ℝ × ℝ) :
    symb (dynK m n ℓ) k = symb (S.MJ G J) k + symb (S.RJ G h J) k := by
  rw [S.dynK_eq hn hm hℓ h J]
  exact symb_add (S.summable_MJ hn hm hℓ hG J) (S.summable_RJ hn hm hℓ h hG J) k

end

end SPair

/-! ### Kernels with a lower bound -/

lemma integral_symb {M : Site → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, Summable fun z => |M z i j|)
    (i j : Fin 2) : ∫ k, symb M k i j ∂μ₂ = M 0 i j := by
  have h := integral_symb_mul hM i j (g := fun _ => 1) (integrable_const _)
  simp only [one_mul, mul_one, integral_cosS, mul_ite, mul_zero] at h
  exact h.unique (hasSum_ite_eq 0 (M 0 i j) |>.congr_fun fun z => by
    by_cases hz : z = 0
    · subst hz; simp
    · simp [hz])

lemma exists_shift (A : Finset Site) : ∃ K : ℕ, 0 < K ∧ ∀ v ∈ A, v + ((K : ℤ), 0) ∉ A := by
  refine ⟨2 * ∑ v ∈ A, v.1.natAbs + 1, by omega, fun v hv h => ?_⟩
  have h1 := Finset.single_le_sum (f := fun v : Site => v.1.natAbs) (fun _ _ => Nat.zero_le _) hv
  have h2 := Finset.single_le_sum (f := fun v : Site => v.1.natAbs) (fun _ _ => Nat.zero_le _) h
  simp only [Prod.fst_add] at h1 h2
  generalize (∑ v ∈ A, v.1.natAbs) = s at *
  omega

section

variable {M : Site → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, Summable fun z => |M z i j|)
  (hs : ∀ z, (M z)ᵀ = M z) (he : ∀ z, M (-z) = M z) {c : ℝ} (hc : 0 < c)
  (hl : ∀ (k : ℝ × ℝ) (x : Fin 2 → ℝ), c * sym k * (x ⬝ᵥ x) ≤ x ⬝ᵥ symb M k *ᵥ x)

include hM hs hc hl

omit hM in
lemma symb_posDef {k : ℝ × ℝ} (hk : 0 < sym k) : (symb M k).PosDef := by
  refine posDef_of (symb_symm hs k) fun x hx => lt_of_lt_of_le ?_ (hl k x)
  have h1 : 0 < x ⬝ᵥ x := by
    rw [← star_trivial x]
    simpa using dotProduct_star_self_pos_iff.mpr hx
  positivity

omit hM in
lemma symb_det_ge (k : ℝ × ℝ) : (c * sym k) ^ 2 ≤ (symb M k).det := by
  have h1 := (det_shift_ge (P := symb M k - (c * sym k) • 1) (κ := c * sym k) (by
    rw [transpose_sub, symb_symm hs, transpose_smul, transpose_one]) (fun x => by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      exact sub_nonneg.mpr (hl k x)) (mul_nonneg hc.le (sym_nonneg k))).1
  rwa [sub_add_cancel] at h1

omit hs hc hl in
lemma symb_det_le : ∃ B : ℝ, 1 ≤ B ∧ ∀ k, (symb M k).det ≤ B := by
  refine ⟨1 + (∑' z, |M z 0 0|) * (∑' z, |M z 1 1|) + (∑' z, |M z 0 1|) * (∑' z, |M z 1 0|), ?_,
    fun k => ?_⟩
  · have : ∀ i j, 0 ≤ ∑' z, |M z i j| := fun i j => tsum_nonneg fun z => abs_nonneg _
    have := mul_nonneg (this 0 0) (this 1 1)
    have := mul_nonneg (‹∀ i j, 0 ≤ ∑' z, |M z i j|› 0 1) (‹∀ i j, 0 ≤ ∑' z, |M z i j|› 1 0)
    linarith
  · rw [det_fin_two]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    have h := fun i j => abs_symb_le hM i j k
    have h1 := mul_le_mul (h 0 0) (h 1 1) (abs_nonneg _) ((abs_nonneg _).trans (h 0 0))
    have h2 := mul_le_mul (h 0 1) (h 1 0) (abs_nonneg _) ((abs_nonneg _).trans (h 0 1))
    linarith

/-- The logarithm of the determinant is integrable. -/
lemma integrable_log_det : Integrable (fun k => Real.log (symb M k).det) μ₂ := by
  obtain ⟨B, hB, h⟩ := symb_det_le hM
  have hcont : Continuous fun k => (symb M k).det := by
    simp_rw [det_fin_two]
    exact ((continuous_symb hM 0 0).mul (continuous_symb hM 1 1)).sub
      ((continuous_symb hM 0 1).mul (continuous_symb hM 1 0))
  have hi : Integrable (fun k => Real.log B + 2 * |Real.log c| + 2 * |Real.log (sym k)|) μ₂ :=
    (integrable_const _).add (integrable_log_sym.abs.const_mul 2)
  refine hi.mono' (Real.measurable_log.comp hcont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_sym_pos] with k hk
  have h1 := symb_det_ge hs hc hl k
  have h2 : 0 < (c * sym k) ^ 2 := by positivity
  have h3 := Real.log_le_log h2 h1
  have h4 := Real.log_le_log (h2.trans_le h1) (h k)
  rw [Real.log_pow, Real.log_mul hc.ne' hk.ne'] at h3
  push_cast at h3
  have h5 := Real.log_nonneg hB
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), neg_abs_le (Real.log (sym k))]
  · linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log (sym k))]

include he

/-- Poincaré's inequality for the truncations. -/
lemma tm_lower (A : Finset Site) {K : ℕ} (hK : ∀ v ∈ A, v + ((K : ℤ), 0) ∉ A) (u : A × Fin 2 → ℝ) :
    c * (u ⬝ᵥ u) ≤ (K : ℝ) ^ 2 * (u ⬝ᵥ tm M A *ᵥ u) := by
  have h1 := poincare A u hK
  have h2 : ∫ k, c * (sym k * ffn u k) ∂μ₂ ≤ u ⬝ᵥ tm M A *ᵥ u := by
    rw [← kr_symb hM he, quad_tm_kr (integrable_symb hM)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun k => ?_) (integrable_ffm (integrable_symb hM) u)
      (Eventually.of_forall fun k => ?_)
    · exact mul_nonneg hc.le (mul_nonneg (sym_nonneg k) (ffn_nonneg u k))
    · dsimp only [ffn]
      rw [← mul_assoc, ← ffm_smul]
      refine ffm_mono (fun x => ?_) u k
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      exact hl k x
  rw [integral_const_mul] at h2
  calc c * (u ⬝ᵥ u) ≤ c * ((K : ℝ) ^ 2 * ∫ k, sym k * ffn u k ∂μ₂) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = (K : ℝ) ^ 2 * (c * ∫ k, sym k * ffn u k ∂μ₂) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

lemma tm_posDef (A : Finset Site) : (tm M A).PosDef := by
  obtain ⟨K, hK0, hK⟩ := exists_shift A
  refine posDef_of (tm_symm hs he) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := by
    rw [← star_trivial x]
    simpa using dotProduct_star_self_pos_iff.mpr hx
  have h2 := tm_lower hM hs he hc hl A hK x
  have h3 : 0 < (K : ℝ) ^ 2 * (x ⬝ᵥ tm M A *ᵥ x) := lt_of_lt_of_le (by positivity) h2
  have h4 : (0 : ℝ) < K := by exact_mod_cast hK0
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h3

lemma tm_log_det_ge (A : Finset Site) :
    A.card * ∫ k, Real.log (symb M k).det ∂μ₂ ≤ Real.log (tm M A).det := by
  have h := jensen_det (integrable_symb hM)
    (by filter_upwards [ae_sym_pos] with k hk using symb_posDef hs hc hl hk)
    (integrable_log_det hM hs hc hl) A (by rw [kr_symb hM he]; exact tm_posDef hM hs he hc hl A)
  rwa [kr_symb hM he] at h

lemma tm_log_det_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, Real.log (tm M (box0 N)).det ≤
    (N : ℝ) ^ 2 * (∫ k, Real.log (symb M k).det ∂μ₂ + ε) :=
  szego_upper hM hs he (fun k x => (mul_nonneg (mul_nonneg hc.le (sym_nonneg k))
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (hl k x))
    (integrable_log_det hM hs hc hl)
    (by filter_upwards [ae_sym_pos] with k hk using (symb_posDef hs hc hl hk).det_pos)
    (fun N => tm_posDef hM hs he hc hl _) hε

end

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

section

variable (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)

include hn hm hℓ

omit hn hm hℓ in
/-- Smooth square roots of the Fourier term. -/
lemma exists_G {ε : ℝ} (hε : 0 < ε) : ∃ (G : Ker) (h : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ), (∀ ξ, 0 ≤ G.k ξ) ∧
    G.k 0 = 0 ∧ G.Rapid ∧ G.sqr.Rapid ∧ -((S.K.dif G h).ddF 0).trace ≤ ε := by
  obtain ⟨G, h0, h1, h2, h3, h4, h5⟩ := exists_sqrt S.K S.kpos (ε := ε / (2 * π) ^ 2) (by positivity)
  refine ⟨G, h1, h0, h2, G.rapid h3 h4, G.sqr.rapid (h3.pow 2)
    (h4.comp_left (g := fun x : ℝ => x ^ 2) (by simp)), ?_⟩
  rw [Ker.trace_ddF]
  rw [le_div_iff₀ (by positivity), mul_comm] at h5
  exact h5

include S in
/-- The lower bound for the dynamical matrix. -/
theorem dynK_lower : ∃ c : ℝ, 0 < c ∧ ∀ (k : ℝ × ℝ) (x : Fin 2 → ℝ),
    c * sym k * (x ⬝ᵥ x) ≤ x ⬝ᵥ symb (dynK m n ℓ) k *ᵥ x := by
  obtain ⟨c, hc, h⟩ := S.symb_lower hn hm hℓ
  obtain ⟨G, h1, h0, h2, h3, h4, -⟩ := S.exists_G one_pos
  refine ⟨c, hc, fun k x => ?_⟩
  rw [S.symb_dynK_ge hn hm hℓ h1 h4 ℓ, add_mulVec, dotProduct_add]
  linarith [h G ℓ h4 le_rfl k x, S.symb_RJ_nonneg hn hm hℓ h1 h4 ℓ k x]

lemma exists_J {ε : ℝ} (hε : 0 < ε) : ∃ J : ℝ, ℓ ≤ J ∧
    ∀ i : Fin 2, ∑' p : NZ, (S.Q (triPoint ℓ p.1) - S.QJ J p.1) i i ≤ ε := by
  have h : ∀ i : Fin 2, Tendsto (fun J : ℝ => ∑' p : NZ, (S.Q (triPoint ℓ p.1) - S.QJ J p.1) i i) atTop
      (𝓝 0) := fun i => by
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (J : ℝ) (p : NZ) => (S.Q (triPoint ℓ p.1) - S.QJ J p.1) i i) (g := fun _ => 0)
      (S.summable_Q hn hm hℓ i i) (fun p => ?_) (Eventually.of_forall fun J p => ?_)
    · simpa using h1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖triPoint ℓ p.1‖] with J hJ
      unfold QJ; rw [ite_eq_left hJ]; simp
    · unfold QJ; split_ifs
      · simp
      · rw [sub_zero, Real.norm_eq_abs]
  have h2 := ((h 0).eventually (gt_mem_nhds hε)).and
    (((h 1).eventually (gt_mem_nhds hε)).and (eventually_ge_atTop ℓ))
  obtain ⟨J, j0, j1, j2⟩ := h2.exists
  exact ⟨J, j2, fun i => by fin_cases i; exacts [j0.le, j1.le]⟩

/-- **The approximation of the dynamical matrix from below.** -/
theorem exists_harm : ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ (G : Ker) (J : ℝ), (∀ ξ, 0 ≤ G.k ξ) ∧
    (∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) ∧ G.k 0 = 0 ∧ G.Rapid ∧ 0 < J ∧
    (∀ A : Finset Site, (tm (S.MJ G J) A).PosDef ∧
      A.card * (ldD m n ℓ - η) ≤ Real.log (tm (S.MJ G J) A).det) ∧
    ∀ (A : Finset Site) (K : ℕ), (∀ v ∈ A, v + ((K : ℤ), 0) ∉ A) → ∀ u : A × Fin 2 → ℝ,
      c * (u ⬝ᵥ u) ≤ (K : ℝ) ^ 2 * (u ⬝ᵥ tm (S.MJ G J) A *ᵥ u) := by
  obtain ⟨c, hc, h⟩ := S.symb_lower hn hm hℓ
  refine ⟨c, hc, fun η hη => ?_⟩
  obtain ⟨B, hB, hdet⟩ := symb_det_le (summable_dynK hn hm hℓ)
  -- the region where the symbol is small
  set b : ℝ × ℝ → ℝ := fun k => Real.log B + 2 * |Real.log c| + 2 * |Real.log (sym k)| with hb
  have hbi : Integrable b μ₂ := (integrable_const _).add (integrable_log_sym.abs.const_mul 2)
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    have := Real.log_nonneg hB; simp only [hb]; positivity
  obtain ⟨κ, hκ, hκb⟩ : ∃ κ : ℝ, 0 < κ ∧ ∫ k, {k | sym k < κ}.indicator b k ∂μ₂ < η / 2 := by
    have ht : Tendsto (fun κ : ℝ => ∫ k, {k | sym k < κ}.indicator b k ∂μ₂) (𝓝[>] 0)
        (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂μ₂)) := by
      refine tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall fun κ => ?_)
        (Eventually.of_forall fun κ => Eventually.of_forall fun k => ?_) hbi ?_
      · exact hbi.aestronglyMeasurable.indicator (measurableSet_lt continuous_sym.measurable
          measurable_const)
      · rw [Real.norm_of_nonneg (indicator_nonneg (fun k _ => hb0 k) k)]
        exact indicator_le_self' (fun k _ => hb0 k) k
      · filter_upwards [ae_sym_pos] with k hk
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hk)] with κ hκ
        have h1 : k ∉ {k | sym k < κ} := fun h =>
          absurd (show sym k < κ from h) (not_lt.mpr (show κ ≤ sym k from hκ))
        exact (indicator_of_notMem h1 b).symm
    rw [integral_zero] at ht
    obtain ⟨κ, h1, h2⟩ := ((ht.eventually (gt_mem_nhds (half_pos hη))).and self_mem_nhdsWithin).exists
    exact ⟨κ, h2, h1⟩
  set ε := c * κ * η / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨G, g1, g0, g2, g3, g4, g5⟩ := S.exists_G (half_pos hε0)
  obtain ⟨J, hJ, hJt⟩ := S.exists_J hn hm hℓ (by positivity : 0 < ε / 4)
  have hM := S.summable_MJ hn hm hℓ g4 J
  have hl := h G J g4 hJ
  have hsD := summable_dynK (m := m) (n := n) hn hm hℓ
  have hlD : ∀ (k : ℝ × ℝ) (x : Fin 2 → ℝ), c * sym k * (x ⬝ᵥ x) ≤ x ⬝ᵥ symb (dynK m n ℓ) k *ᵥ x :=
    fun k x => by
      rw [S.symb_dynK_ge hn hm hℓ g1 g4 J, add_mulVec, dotProduct_add]
      linarith [hl k x, S.symb_RJ_nonneg hn hm hℓ g1 g4 J k x]
  have iD := integrable_log_det hsD (dynK_symm m n ℓ) hc hlD
  have iM := integrable_log_det hM (S.MJ_symm G J) hc hl
  have hR := S.summable_RJ hn hm hℓ g1 g4 J
  have iR : Integrable (fun k => (symb (S.RJ G g1 J) k).trace) μ₂ := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    exact (integrable_symb hR 0 0).add (integrable_symb hR 1 1)
  have hRt : ∫ k, (symb (S.RJ G g1 J) k).trace ∂μ₂ ≤ ε := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    rw [integral_add (integrable_symb hR 0 0) (integrable_symb hR 1 1), integral_symb hR, integral_symb hR]
    have e : ∀ i, S.RJ G g1 J 0 i i = ∑' p : NZ, (S.Q (triPoint ℓ p.1) - S.QJ J p.1) i i +
        -(S.K.dif G g1).ddF 0 i i := fun i => by
      change lap _ 0 i i + hK _ _ 0 i i = _
      rw [lap_zero, hK, triPoint_zero', Matrix.neg_apply]
    rw [e, e]
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply] at g5
    linarith [hJt 0, hJt 1]
  have hint : ldD m n ℓ - η ≤ ∫ k, Real.log (symb (S.MJ G J) k).det ∂μ₂ := by
    have hpt : ∀ᵐ k ∂μ₂, Real.log (symb (dynK m n ℓ) k).det - Real.log (symb (S.MJ G J) k).det ≤
        (symb (S.RJ G g1 J) k).trace / (c * κ) + {k | sym k < κ}.indicator b k := by
      filter_upwards [ae_sym_pos] with k hk
      have p1 := symb_posDef (S.MJ_symm G J) hc hl hk
      have p2 := symb_posDef (dynK_symm m n ℓ) hc hlD hk
      have e := S.symb_dynK_ge hn hm hℓ g1 g4 J k
      have r0 := S.symb_RJ_nonneg hn hm hℓ g1 g4 J k
      have r1 : 0 ≤ (symb (S.RJ G g1 J) k).trace := by
        have a := r0 ![1, 0]
        have b := r0 ![0, 1]
        rw [dot_quad] at a b
        simp [Fin.sum_univ_two] at a b
        rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
        linarith
      by_cases hκk : sym k < κ
      · rw [indicator_of_mem (show k ∈ {k | sym k < κ} from hκk)]
        have h1 := symb_det_ge (S.MJ_symm G J) hc hl k
        have h2 : 0 < (c * sym k) ^ 2 := by positivity
        have h3 := Real.log_le_log h2 h1
        rw [Real.log_pow, Real.log_mul hc.ne' hk.ne'] at h3
        push_cast at h3
        have h4 := Real.log_le_log p2.det_pos (hdet k)
        have h5 : 0 ≤ (symb (S.RJ G g1 J) k).trace / (c * κ) := by positivity
        simp only [hb]
        linarith [neg_abs_le (Real.log c), neg_abs_le (Real.log (sym k))]
      · rw [indicator_of_notMem (show k ∉ {k | sym k < κ} from hκk), add_zero]
        push Not at hκk
        have h1 := log_det_diff p2 p1 (c := c * κ) (by positivity) (fun x => by
          refine le_trans ?_ (hl k x)
          have : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          gcongr) (fun x => by
          rw [e, add_mulVec, dotProduct_add]; linarith [r0 x])
        have e2 : (symb (dynK m n ℓ) k).trace - (symb (S.MJ G J) k).trace = (symb (S.RJ G g1 J) k).trace := by
          rw [e, trace_add]; ring
        rw [e2] at h1
        linarith
    have hind : Integrable ({k | sym k < κ}.indicator b) μ₂ :=
      hbi.indicator (measurableSet_lt continuous_sym.measurable measurable_const)
    have h1 := integral_mono_ae (iD.sub iM) ((iR.div_const (c * κ)).add hind) hpt
    have e1 := integral_sub iD iM
    have e2 := integral_add (iR.div_const (c * κ)) hind
    have h2 : ∫ k, (symb (S.RJ G g1 J) k).trace / (c * κ) ∂μ₂ ≤ η / 2 := by
      rw [integral_div, div_le_iff₀ (by positivity)]
      refine hRt.trans (le_of_eq ?_)
      rw [hε]; ring
    have h3 := e1.symm.trans_le (h1.trans_eq e2)
    unfold ldD
    linarith
  refine ⟨G, J, g0, g1, g2, g3, hℓ.trans_le hJ, fun A => ⟨tm_posDef hM (S.MJ_symm G J) (S.MJ_even G J) hc hl A,
    ?_⟩, fun A K hK u => tm_lower hM (S.MJ_symm G J) (S.MJ_even G J) hc hl A hK u⟩
  exact (mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg _)).trans
    (tm_log_det_ge hM (S.MJ_symm G J) (S.MJ_even G J) hc hl A)

end

end SPair

end LJ.Low
