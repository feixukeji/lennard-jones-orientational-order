import LJLow.Defect

/-!
# The number of points which are not hexagonal: frozen boundary conditions at the optimal spacing

A frozen configuration is put on a torus of large period; its excess differs from the excess of the
periodic configuration by the interaction with the periodic images, which tends to zero.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LJ.Gen

/-- Unfolding of a lattice sum along cosets. -/
lemma tsum_unfold {K : Type*} (φ : K → ℤ × ℤ) (F : Finset (ℤ × ℤ))
    (hb : Function.Bijective fun q : F × K => (q.1 : ℤ × ℤ) + φ q.2) {g : ℤ × ℤ → ℝ}
    (hg : Summable g) : ∑ p : F, ∑' k, g (p.1 + φ k) = ∑' v, g v := by
  have h1 := (Equiv.ofBijective _ hb).summable_iff.mpr hg
  rw [← (Equiv.ofBijective _ hb).tsum_eq g, ← tsum_fintype (L := SummationFilter.unconditional _)]
  exact (h1.tsum_prod).symm

/-- The square block of side `2R`. -/
def blkR (R : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (-(R : ℤ)) R ×ˢ Finset.Ico (-(R : ℤ)) R

lemma mem_blkR {R : ℕ} {p : ℤ × ℤ} :
    p ∈ blkR R ↔ (-(R : ℤ) ≤ p.1 ∧ p.1 < R) ∧ (-(R : ℤ) ≤ p.2 ∧ p.2 < R) := by
  unfold blkR; rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]

/-- Multiples of the period. -/
def mulR (R : ℕ) (s : ℤ × ℤ) : ℤ × ℤ := (2 * R * s.1, 2 * R * s.2)

lemma mulR_uniq {R : ℕ} {a c s t : ℤ} (h1 : -(R : ℤ) ≤ a ∧ a < R) (h2 : -(R : ℤ) ≤ c ∧ c < R)
    (h : a + 2 * R * s = c + 2 * R * t) : a = c ∧ s = t := by
  have h3 : s = t := by
    have h4 : 2 * (R : ℤ) * (s - t) = c - a := by linear_combination h
    have h5 : (2 * (R : ℤ)) * |s - t| < 2 * R * 1 := by
      have : |2 * (R : ℤ) * (s - t)| < 2 * R := by rw [h4, abs_lt]; omega
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * R)] at this
      linarith
    have h6 : |s - t| < 1 := lt_of_mul_lt_mul_left h5 (by positivity)
    have h7 : s - t = 0 := Int.abs_lt_one_iff.mp h6
    omega
  subst h3
  exact ⟨by linarith, rfl⟩

lemma blkR_bij {R : ℕ} (hR : 0 < R) :
    Function.Bijective fun q : blkR R × (ℤ × ℤ) => (q.1 : ℤ × ℤ) + mulR R q.2 := by
  constructor
  · rintro ⟨⟨p, hp⟩, s⟩ ⟨⟨p', hp'⟩, s'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [mulR, Prod.fst_add, Prod.snd_add] at h1 h2
    rw [mem_blkR] at hp hp'
    obtain ⟨a1, a2⟩ := mulR_uniq hp.1 hp'.1 h1
    obtain ⟨b1, b2⟩ := mulR_uniq hp.2 hp'.2 h2
    exact Prod.ext (Subtype.ext (Prod.ext a1 b1)) (Prod.ext a2 b2)
  · intro v
    have hR' : (0 : ℤ) < 2 * R := by positivity
    have key : ∀ x : ℤ, (-(R : ℤ) ≤ (x + R) % (2 * R) - R ∧ (x + R) % (2 * R) - R < R) ∧
        (x + R) % (2 * R) - R + 2 * R * ((x + R) / (2 * R)) = x := fun x => by
      have h1 := Int.emod_nonneg (x + R) hR'.ne'
      have h2 := Int.emod_lt_of_pos (x + R) hR'
      have h3 := Int.emod_add_mul_ediv (x + R) (2 * R)
      refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
    refine ⟨⟨⟨((v.1 + R) % (2 * R) - R, (v.2 + R) % (2 * R) - R), mem_blkR.mpr
      ⟨(key v.1).1, (key v.2).1⟩⟩, ((v.1 + R) / (2 * R), (v.2 + R) / (2 * R))⟩, ?_⟩
    exact Prod.ext (key v.1).2 (key v.2).2

lemma card_blkR (R : ℕ) : (blkR R).card = (2 * R) ^ 2 := by
  have : ((R : ℤ) - -(R : ℤ)).toNat = 2 * R := by omega
  unfold blkR
  rw [Finset.card_product, Int.card_Ico, this, pow_two]

lemma triPoint_mulR (a : ℝ) (R : ℕ) (s : ℤ × ℤ) :
    triPoint a (mulR R s) = triPoint (2 * R * a) s := by
  ext i; fin_cases i <;> simp [triPoint, mulR] <;> ring

/-- The basis of the period lattice. -/
noncomputable def pbas {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) : Module.Basis (Fin 2) ℝ Plane :=
  tbasis (2 * R * a * Real.sqrt OAI.SharpPlanar.b)
    (mul_pos (by positivity) sqrt_b_pos).ne'

lemma lvec_pbas {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) (n : Fin 2 → ℤ) :
    lvec (pbas ha hR) n = triPoint a (mulR R (n 0, n 1)) := by
  have h := Ker.lvec_tri (ℓ := 2 * R * a) (by positivity) n
  unfold pbas
  rw [h, Local.negPair_apply, Local.triPoint_neg, neg_neg, triPoint_mulR]

/-- Points near the origin have small labels. -/
lemma mem_blkR_of_norm {a : ℝ} (ha : 0 < a) {R : ℕ} {p : ℤ × ℤ} (h : 2 * ‖triPoint a p‖ < a * R) :
    p ∈ blkR R := by
  have h1 := norm_triPoint_sq a p
  rw [hexNat_cast] at h1
  have h2 : ∀ x y : ℝ, a ^ 2 * (x ^ 2 + x * y + y ^ 2) = ‖triPoint a p‖ ^ 2 → |x| < R := by
    intro x y hxy
    have h3 : (a * |x|) ^ 2 ≤ (2 * ‖triPoint a p‖) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, ← hxy]
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (x / 2 + y)), mul_nonneg (sq_nonneg a) (sq_nonneg x),
        mul_nonneg (sq_nonneg a) (sq_nonneg (x + 2 * y))]
    have h4 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h3
    exact lt_of_mul_lt_mul_left (h4.trans_lt h) ha.le
  have h3 := h2 p.1 p.2 h1.symm
  have h4 := h2 p.2 p.1 (by rw [h1]; ring)
  rw [mem_blkR]
  have h5 : |p.1| < (R : ℤ) := by exact_mod_cast h3
  have h6 : |p.2| < (R : ℤ) := by exact_mod_cast h4
  rw [abs_lt] at h5 h6
  omega

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

/-- The periodised potential. -/
noncomputable def Uper (m n a : ℝ) (R : ℕ) (z : Plane) : ℝ :=
  ∑' s : ℤ × ℤ, Gen.V m n ‖z + triPoint a (mulR R s)‖

lemma mulR_neg (R : ℕ) (s : ℤ × ℤ) : mulR R (-s) = -mulR R s := by
  unfold mulR; exact Prod.ext (by simp) (by simp)

lemma Uper_neg (m n a : ℝ) (R : ℕ) (z : Plane) : Uper m n a R (-z) = Uper m n a R z := by
  unfold Uper
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun s => ?_
  rw [Equiv.neg_apply, mulR_neg, Local.triPoint_neg, ← neg_add, norm_neg]

include hn hm

lemma summable_Uper {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) (z : Plane) :
    Summable fun s : ℤ × ℤ => Gen.V m n ‖z + triPoint a (mulR R s)‖ := by
  have h := (Equiv.neg (ℤ × ℤ)).summable_iff.mpr
    (summable_V hn hm (show 0 < 2 * R * a by positivity) z)
  refine h.congr fun s => ?_
  rw [Function.comp_apply, Equiv.neg_apply, Local.triPoint_neg, sub_neg_eq_add, triPoint_mulR]

/-- The interaction with the periodic images tends to zero. -/
lemma tendsto_Uper {a : ℝ} (ha : 0 < a) (z : Plane) :
    Tendsto (fun R : ℕ => Uper m n a R z) atTop (𝓝 (Gen.V m n ‖z‖)) := by
  obtain ⟨D, hD, h⟩ := SPair.abs_V_le hn hm ha
  have e0 : Gen.V m n ‖z‖ = ∑' s : ℤ × ℤ, if s = 0 then Gen.V m n ‖z‖ else 0 :=
    (tsum_ite_eq (0 : ℤ × ℤ) fun _ => Gen.V m n ‖z‖).symm
  rw [e0]
  have hdom : Summable fun s : ℤ × ℤ => |Gen.V m n ‖z‖| * (if s = 0 then 1 else 0) +
      D * ((1 + ‖z‖) ^ n * dcy n (triPoint a s)) :=
    ((summable_of_hasFiniteSupport ((Set.finite_singleton (0 : ℤ × ℤ)).subset fun s hs => by
      by_contra h0
      exact hs (ite_eq_right h0))).mul_left _).add (((summable_dcy_zero ha hn).mul_left _).mul_left _)
  have hbig : ∀ᶠ R : ℕ in atTop, ‖z‖ + a ≤ 2 * R * a ∧ 1 ≤ R := by
    obtain ⟨R0, hR0⟩ := exists_nat_ge ((‖z‖ + a) / a)
    filter_upwards [eventually_ge_atTop (max 1 R0)] with R hR
    refine ⟨?_, (le_max_left _ _).trans hR⟩
    have h1 : (R0 : ℝ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hR
    rw [div_le_iff₀ ha] at hR0
    nlinarith [norm_nonneg z]
  have hterm : ∀ R : ℕ, ‖z‖ + a ≤ 2 * R * a → 1 ≤ R → ∀ s : ℤ × ℤ, s ≠ 0 →
      |Gen.V m n ‖z + triPoint a (mulR R s)‖| ≤
        D * ((1 + ‖z‖) ^ n * dcy n (triPoint (2 * R * a) s)) := by
    intro R hR hR1 s hs
    have hRa : 0 < 2 * R * a := by positivity
    have h1 := norm_triPoint_pos hRa hs
    rw [triPoint_mulR]
    have h2 : a ≤ ‖z + triPoint (2 * R * a) s‖ := by
      have := norm_sub_le (z + triPoint (2 * R * a) s) z
      rw [add_sub_cancel_left] at this
      linarith
    refine (h _ h2).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have h3 := dcy_shift (r := n) (by linarith) z (-triPoint (2 * R * a) s)
    rwa [sub_neg_eq_add, dcy_neg] at h3
  refine tendsto_tsum_of_dominated_convergence hdom (fun s => ?_) ?_
  · by_cases hs : s = 0
    · subst hs
      refine tendsto_const_nhds.congr fun R => ?_
      rw [ite_eq_left rfl]
      have : mulR R 0 = 0 := by simp [mulR]
      rw [this, triPoint_zero', add_zero]
    · rw [ite_eq_right hs]
      have h1 : 0 < ‖triPoint a s‖ := ha.trans_le (norm_triPoint_pos ha hs)
      have h2 : Tendsto (fun R : ℕ => D * ((1 + ‖z‖) ^ n * ((1 + 2 * (R : ℝ) * ‖triPoint a s‖)) ^ (-n)))
          atTop (𝓝 (D * ((1 + ‖z‖) ^ n * 0))) := by
        refine Tendsto.const_mul _ (Tendsto.const_mul _ ?_)
        refine (tendsto_rpow_neg_atTop (by linarith : 0 < n)).comp ?_
        refine tendsto_atTop_add_const_left _ _ ?_
        exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)).atTop_mul_const h1
      rw [mul_zero, mul_zero] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [hbig] with R hR
      refine (hterm R hR.1 hR.2 s hs).trans (le_of_eq ?_)
      unfold dcy
      have : ‖triPoint (2 * R * a) s‖ = 2 * R * ‖triPoint a s‖ := by
        have e : triPoint (2 * R * a) s = (2 * R : ℝ) • triPoint a s := by
          ext i; fin_cases i <;> simp [triPoint] <;> ring
        rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [this]
  · filter_upwards [hbig] with R hR s
    by_cases hs : s = 0
    · subst hs
      have : mulR R 0 = 0 := by simp [mulR]
      rw [this, triPoint_zero', add_zero, ite_eq_left rfl, mul_one, Real.norm_eq_abs]
      have : 0 ≤ D * ((1 + ‖z‖) ^ n * dcy n 0) :=
        mul_nonneg hD (mul_nonneg (by positivity) (dcy_pos _ _).le)
      linarith
    · rw [ite_eq_right hs, mul_zero, zero_add]
      refine (hterm R hR.1 hR.2 s hs).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hD
      unfold dcy
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have e : triPoint (2 * R * a) s = (2 * R : ℝ) • triPoint a s := by
        ext i; fin_cases i <;> simp [triPoint] <;> ring
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR.2
      nlinarith [norm_nonneg (triPoint a s)]

omit hn hm in
/-- Hexagonality depends only on near points. -/
lemma HexS.congr_near {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hθ : θ ≤ 1 / 50) {Y Y' : Set Plane} {p : Plane}
    (hnear : ∀ q, ‖q - p‖ ≤ 13 / 10 * ℓ → (q ∈ Y' ↔ q ∈ Y)) (h : HexS ℓ θ Y' p) : HexS ℓ θ Y p := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ν, fun k => ⟨(hnear _ ?_).mp (h1 k).1, (h1 k).2⟩,
    fun q hq hne hd => h2 q ((hnear q hd).mpr hq) hne hd, h3, h4, h5⟩
  have h7 := (abs_le.mp (h3 k)).2
  have h8 : θ * ℓ ^ 2 ≤ 1 / 50 * ℓ ^ 2 := mul_le_mul_of_nonneg_right hθ (by positivity)
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [pow_pos hℓ 2]

omit hn hm in
/-- The indices of the periodised configuration. -/
abbrev PIdx (S : Finset (ℤ × ℤ)) (ι : Type) (R : ℕ) : Type := ι ⊕ {p : blkR R // p.1 ∉ S}

omit hn hm in
/-- The points of the periodised configuration. -/
noncomputable def pyt (a : ℝ) (S : Finset (ℤ × ℤ)) {ι : Type} (x : ι → Plane) (R : ℕ) :
    PIdx S ι R → Plane := Sum.elim x fun p => triPoint a p.1.1

omit hn hm in
lemma pfar {a r : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) (hRa : 2 * r + 4 * a < a * R)
    (s : ℤ × ℤ) (hs : s ≠ 0) : 2 * r + 4 * a < ‖triPoint a (mulR R s)‖ := by
  rw [triPoint_mulR]
  have h1 := norm_triPoint_pos (show 0 < 2 * R * a by positivity) hs
  have h2 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  nlinarith

omit hn hm in
lemma notMem_shift {S : Finset (ℤ × ℤ)} {R : ℕ} (hR : 0 < R) (hSF : S ⊆ blkR R)
    (p : {p : blkR R // p.1 ∉ S}) (s : ℤ × ℤ) : p.1.1 + mulR R s ∉ S := by
  intro hmem
  have h1 := hSF hmem
  have h2 := (blkR_bij hR).1 (a₁ := (p.1, s)) (a₂ := (⟨_, h1⟩, 0)) (by
    change p.1.1 + mulR R s = p.1.1 + mulR R s + mulR R 0
    rw [show mulR R 0 = 0 by simp [mulR], add_zero])
  have h3 : p.1.1 = p.1.1 + mulR R s := congrArg (fun q => (q.1 : ℤ × ℤ)) h2
  rw [← h3] at hmem
  exact p.2 hmem

omit hn hm in
/-- A frozen configuration on a large torus. -/
lemma exists_per {a : ℝ} (ha : 0 < a) (S : Finset (ℤ × ℤ)) {ι : Type} [Fintype ι] (x : ι → Plane)
    (hx : Function.Injective (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ S} => triPoint a p.1)) {r : ℝ}
    (hr0 : 0 ≤ r) (hrx : ∀ i, ‖x i‖ ≤ r) (hrS : ∀ s ∈ S, ‖triPoint a s‖ ≤ r) {R : ℕ} (hR : 0 < R)
    (hRa : 2 * r + 4 * a < a * R) : ∃ (C : PeriodicConfig) (e : Fin C.n ≃ PIdx S ι R),
      (∀ i, C.pts i = pyt a S x R (e i)) ∧ ∀ s, pv C s = triPoint a (mulR R s) := by
  classical
  have hxi : Function.Injective x := fun i j e =>
    Sum.inl_injective (hx (show Sum.elim x _ (Sum.inl i) = Sum.elim x _ (Sum.inl j) from e))
  have hSF : S ⊆ blkR R := fun s hs => mem_blkR_of_norm ha (by linarith [hrS s hs])
  set B := pbas ha hR with hB
  have hspan : ∀ z, z ∈ Submodule.span ℤ (Set.range B) ↔ ∃ s : ℤ × ℤ, triPoint a (mulR R s) = z := by
    intro z
    have h1 := mem_lattice_iff ⟨B, 1, one_pos, fun _ => 0, fun i j _ => Subsingleton.elim i j⟩ z
    refine Iff.trans h1 ⟨fun ⟨n, hn⟩ => ⟨(n 0, n 1), by rw [← hn]; exact (lvec_pbas ha hR n).symm⟩,
      fun ⟨s, hs⟩ => ⟨![s.1, s.2], by rw [← hs]; exact lvec_pbas ha hR _⟩⟩
  have hinc : ∀ j k : PIdx S ι R, pyt a S x R j - pyt a S x R k ∈ Submodule.span ℤ (Set.range B) →
      j = k := by
    have hlat : ∀ i (p : {p : blkR R // p.1 ∉ S}) (s : ℤ × ℤ),
        x i ≠ triPoint a p.1.1 + triPoint a (mulR R s) := by
      intro i p s e
      rw [← triPoint_add'] at e
      have h1 : Sum.elim x (fun p : {p : ℤ × ℤ // p ∉ S} => triPoint a p.1) (Sum.inl i) =
          Sum.elim x (fun p : {p : ℤ × ℤ // p ∉ S} => triPoint a p.1)
            (Sum.inr ⟨_, notMem_shift hR hSF p s⟩) := e
      exact absurd (hx h1) (by simp)
    rintro (i | p) (j | q) h
    · obtain ⟨s, hs⟩ := (hspan _).mp h
      have hs0 : s = 0 := by
        by_contra h0
        have h1 := pfar ha hR hRa s h0
        have h2 := norm_sub_le (x i) (x j)
        have h3 : ‖triPoint a (mulR R s)‖ = ‖x i - x j‖ := by rw [hs]; rfl
        linarith [hrx i, hrx j]
      rw [hs0, show mulR R 0 = 0 by simp [mulR], triPoint_zero'] at hs
      exact congrArg Sum.inl (hxi (sub_eq_zero.mp hs.symm))
    · obtain ⟨s, hs⟩ := (hspan _).mp h
      exact absurd (eq_add_of_sub_eq' (show x i - triPoint a q.1.1 = _ from hs.symm)) (hlat i q s)
    · obtain ⟨s, hs⟩ := (hspan _).mp h
      refine absurd ?_ (hlat j p (-s))
      rw [mulR_neg, Local.triPoint_neg, hs]
      change x j = triPoint a p.1.1 + -(triPoint a p.1.1 - x j); abel
    · obtain ⟨s, hs⟩ := (hspan _).mp h
      have h1 : triPoint a (q.1.1 + mulR R s) = triPoint a (p.1.1 + mulR R 0) := by
        rw [triPoint_add', hs, show mulR R 0 = 0 by simp [mulR], add_zero]
        change triPoint a q.1.1 + (triPoint a p.1.1 - triPoint a q.1.1) = _; abel
      have h2 := (blkR_bij hR).1 (a₁ := (q.1, s)) (a₂ := (p.1, 0)) (triPoint_injective ha h1)
      exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst h2).symm)
  have hJpos : 0 < Fintype.card (PIdx S ι R) := by
    by_cases h : Nonempty (PIdx S ι R)
    · exact Fintype.card_pos
    · exfalso
      rw [not_nonempty_iff] at h
      have h1 : ∀ p : blkR R, p.1 ∈ S := fun p => by
        by_contra h2; exact h.false (Sum.inr ⟨p, h2⟩)
      -- the site far away is not in `S`
      have h2 : ((-(R : ℤ), 0) : ℤ × ℤ) ∈ blkR R := by
        rw [mem_blkR]; constructor <;> constructor <;> dsimp only <;> omega
      have h3 := hrS _ (h1 ⟨_, h2⟩)
      have h4 := norm_triPoint_sq a (-(R : ℤ), 0)
      rw [hexNat_cast] at h4
      have h5 : ‖triPoint a (-(R : ℤ), 0)‖ ^ 2 = (a * R) ^ 2 := by rw [h4]; push_cast; ring
      have h6 := (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h5
      dsimp only at h3
      rw [h6] at h3
      linarith
  set e := (Fintype.equivFin (PIdx S ι R)).symm with he
  refine ⟨⟨B, Fintype.card (PIdx S ι R), hJpos, fun i => pyt a S x R (e i), fun i j h =>
    e.injective (hinc _ _ h)⟩, e, fun i => rfl, fun s => ?_⟩
  rw [pv_eq_lvec]; exact lvec_pbas ha hR _

omit hn hm in
lemma sum_PIdx {a : ℝ} {S : Finset (ℤ × ℤ)} {ι : Type} [Fintype ι] (x : ι → Plane) {R : ℕ}
    (hSF : S ⊆ blkR R) (g : Plane → ℝ) : ∑ j, g (pyt a S x R j) = ∑ p : blkR R, g (triPoint a p.1) +
      ∑ k, SPair.sgn S ι k * g (SPair.spt a S x k) := by
  classical
  have h1 : ∑ p : blkR R, g (triPoint a p.1) =
      ∑ p : {p : blkR R // p.1 ∉ S}, g (triPoint a p.1.1) + ∑ s : S, g (triPoint a s.1) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : blkR R => p.1 ∉ S)]
    congr 1
    refine Fintype.sum_equiv ⟨fun p => ⟨p.1.1, not_not.mp p.2⟩, fun s => ⟨⟨s.1, hSF s.2⟩, not_not.mpr s.2⟩,
      fun p => rfl, fun s => rfl⟩ _ _ fun p => rfl
  rw [h1]
  simp only [pyt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, SPair.sgn, SPair.spt,
    sites, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

omit hn hm in
lemma card_PIdx {S : Finset (ℤ × ℤ)} {ι : Type} [Fintype ι] {R : ℕ} (hSF : S ⊆ blkR R) :
    (Fintype.card (PIdx S ι R) : ℝ) = Fintype.card ι + (blkR R).card - S.card := by
  classical
  have h1 : Fintype.card {p : blkR R // p.1 ∉ S} = (blkR R).card - S.card := by
    rw [← Finset.card_sdiff_of_subset hSF, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun p => ⟨p.1.1, Finset.mem_sdiff.mpr ⟨p.1.2, p.2⟩⟩,
      fun p => ⟨⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩, (Finset.mem_sdiff.mp p.2).2⟩, fun p => rfl, fun p => rfl⟩
  rw [Fintype.card_sum, h1, Nat.cast_add, Nat.cast_sub (Finset.card_le_card hSF)]; ring

/-- Sums of the periodised potential over a block. -/
lemma Uper_fold {a : ℝ} (ha : 0 < a) {R : ℕ} (hR : 0 < R) (z : Plane) :
    ∑ p : blkR R, Uper m n a R (z - triPoint a p.1) = ∑' p : ℤ × ℤ, Gen.V m n ‖z - triPoint a p‖ := by
  rw [← tsum_unfold (mulR R) (blkR R) (blkR_bij hR) (summable_V hn hm ha z)]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Uper
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun s => ?_
  rw [Equiv.neg_apply, mulR_neg, Local.triPoint_neg, triPoint_add']; congr 2; abel

/-- Lattice sums at lattice points. -/
lemma tsum_V_site {a : ℝ} (ha : 0 < a) (v : ℤ × ℤ) :
    ∑' p : ℤ × ℤ, Gen.V m n ‖triPoint a v - triPoint a p‖ = siteSum m n a := by
  have h1 : ∑' p : ℤ × ℤ, Gen.V m n ‖triPoint a v - triPoint a p‖ =
      ∑' p : ℤ × ℤ, Gen.V m n ‖(0 : Plane) - triPoint a p‖ := by
    rw [← (Equiv.addLeft v).tsum_eq]
    refine tsum_congr fun q => ?_
    rw [Equiv.coe_addLeft, triPoint_add']; congr 2; abel
  rw [h1, Local.tsum_split_zero (summable_V hn hm ha 0), triPoint_zero', sub_zero, V_zero hn hm, zero_add]
  exact tsum_congr fun q => by rw [zero_sub, norm_neg]

/-- The sum of the site energies on the torus. -/
lemma sum_site {a : ℝ} (ha : 0 < a) (S : Finset (ℤ × ℤ)) {ι : Type} [Fintype ι] (x : ι → Plane)
    {R : ℕ} (hR : 0 < R) (hSF : S ⊆ blkR R) (C : PeriodicConfig) (e : Fin C.n ≃ PIdx S ι R)
    (hC : ∀ i, C.pts i = pyt a S x R (e i)) (hpv : ∀ s, pv C s = triPoint a (mulR R s)) :
    ∑ i, site C m n i = (blkR R).card * siteSum m n a +
      2 * ∑ k, SPair.sgn S ι k * ∑' p : ℤ × ℤ, Gen.V m n ‖SPair.spt a S x k - triPoint a p‖ +
      ∑ k, ∑ l, SPair.sgn S ι k * SPair.sgn S ι l *
        Uper m n a R (SPair.spt a S x k - SPair.spt a S x l) := by
  classical
  have hUz : ∀ z : Plane, Uz m n z = Gen.V m n ‖z‖ := fun z => by
    by_cases h : z = 0
    · rw [h, Uz_zero, V_zero hn hm]
    · exact Uz_ne m n h
  have hsite : ∀ i, site C m n i = ∑ j, Uper m n a R (C.pts j - C.pts i) := fun i => by
    have h1 := summable_site C hn hm i 0
    have e1 : ∀ q, pY C q - pY C (i, 0) = C.pts q.1 - C.pts i + triPoint a (mulR R q.2) := fun q => by
      rw [pY_sub, sub_zero, hpv]
    rw [← site_eq C i 0, h1.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => tsum_congr fun s => ?_
    rw [e1, hUz]
  have hW := fun z => Uper_fold (R := R) hn hm ha hR z
  have hWp := fun v => tsum_V_site hn hm ha v
  have hfn := Uper_neg m n a R
  generalize Uper m n a R = f at *
  generalize hWd : (fun z : Plane => ∑' p : ℤ × ℤ, Gen.V m n ‖z - triPoint a p‖) = W
  have hWe : ∀ z : Plane, ∑' p : ℤ × ℤ, Gen.V m n ‖z - triPoint a p‖ = W z := fun z => by rw [← hWd]
  simp only [hWe] at hW hWp ⊢
  have hW' : ∀ z, ∑ p : blkR R, f (triPoint a p.1 - z) = W z := fun z => by
    rw [← hW]
    exact Finset.sum_congr rfl fun p _ => by rw [← hfn, neg_sub]
  have hsumJ := fun g => sum_PIdx (a := a) x hSF g
  generalize SPair.sgn S ι = c at *
  generalize SPair.spt a S x = u at *
  generalize pyt a S x R = y at *
  have h1 : ∑ i, site C m n i = ∑ j, ∑ k, f (y k - y j) := by
    rw [Finset.sum_congr rfl fun i _ => hsite i, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp fun k => f (y k - y (e i))]
    exact Finset.sum_congr rfl fun j _ => by rw [hC, hC]
  have h2 : ∀ z, ∑ k, f (y k - z) = W z + ∑ k, c k * f (u k - z) := fun z => by
    rw [hsumJ fun w => f (w - z), hW']
  rw [h1, Finset.sum_congr rfl fun j _ => h2 (y j), hsumJ fun z => W z + ∑ k, c k * f (u k - z)]
  have h3 : ∑ p : blkR R, (W (triPoint a p.1) + ∑ k, c k * f (u k - triPoint a p.1)) =
      (blkR R).card * siteSum m n a + ∑ k, c k * W (u k) := by
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => hWp p.1, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hW]
  have h4 : ∑ k, c k * (W (u k) + ∑ l, c l * f (u l - u k)) =
      ∑ k, c k * W (u k) + ∑ k, ∑ l, c k * c l * f (u k - u l) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← hfn (u k - u l), neg_sub]; ring
  rw [h3, h4]; ring

omit hn hm in
/-- Near a bounded set the periodised configuration agrees with the frozen one. -/
lemma near_iff {a : ℝ} (ha : 0 < a) (S : Finset (ℤ × ℤ)) {ι : Type} [Fintype ι] (x : ι → Plane)
    {r : ℝ} (hrx : ∀ i, ‖x i‖ ≤ r) {R : ℕ} (hR : 0 < R) (hSF : S ⊆ blkR R)
    (hRa : 2 * r + 4 * a < a * R) (C : PeriodicConfig) (e : Fin C.n ≃ PIdx S ι R)
    (hC : ∀ i, C.pts i = pyt a S x R (e i)) (hpv : ∀ s, pv C s = triPoint a (mulR R s)) {q : Plane}
    (hq : ‖q‖ ≤ r + 13 / 10 * a) : (q ∈ range (pY C) ↔ q ∈ SPair.frY a S x) ∧
      (q ∈ SPair.frY a S x → ∃ i, C.pts i = q) := by
  have h2 : q ∈ SPair.frY a S x → ∃ i, C.pts i = q := by
    rintro ⟨k, hk⟩
    have : ∃ j, pyt a S x R j = q := by
      rcases k with i | v
      · exact ⟨Sum.inl i, hk⟩
      · have h1 : triPoint a v.1 = q := hk
        have h0 : ‖q‖ ≤ r + 13 / 10 * a := hq
        exact ⟨Sum.inr ⟨⟨v.1, mem_blkR_of_norm ha (by rw [h1]; linarith)⟩, v.2⟩, hk⟩
    obtain ⟨j, hj⟩ := this
    exact ⟨e.symm j, by rw [hC, Equiv.apply_symm_apply, hj]⟩
  refine ⟨⟨?_, fun h => ?_⟩, h2⟩
  · rintro ⟨⟨i', s⟩, rfl⟩
    have e1 : pY C (i', s) = pyt a S x R (e i') + triPoint a (mulR R s) := by
      unfold pY; dsimp only; rw [hpv, hC]
    rw [e1] at hq ⊢
    rcases hj : e i' with j | v
    · rw [hj] at hq
      have hs0 : s = 0 := by
        by_contra h0
        have h1 := pfar ha hR hRa s h0
        have h2 := norm_sub_le (pyt a S x R (Sum.inl j) + triPoint a (mulR R s)) (pyt a S x R (Sum.inl j))
        rw [add_sub_cancel_left] at h2
        have h3 : ‖pyt a S x R (Sum.inl j)‖ ≤ r := hrx j
        linarith
      rw [hs0, show mulR R 0 = 0 by simp [mulR], triPoint_zero', add_zero]
      exact ⟨Sum.inl j, rfl⟩
    · change triPoint a v.1.1 + triPoint a (mulR R s) ∈ _
      rw [← triPoint_add']
      exact ⟨Sum.inr ⟨v.1.1 + mulR R s, notMem_shift hR hSF v s⟩, rfl⟩
  · obtain ⟨i, hi⟩ := h2 h
    refine ⟨(i, 0), ?_⟩
    unfold pY; dsimp only
    rw [pv_zero, add_zero, hi]

/-- The linear bound for frozen boundary conditions at the optimal spacing. -/
theorem k2_frozen_opt : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ P : SPair m n (spacing m n), P.K.k 0 = 0 →
    ∀ (S : Finset (ℤ × ℤ)) {ι : Type} [Fintype ι] (x : ι → Plane),
    Function.Injective (Sum.elim x fun p : {p : ℤ × ℤ // p ∉ S} => triPoint (spacing m n) p.1) →
    ∀ T : Finset Plane, (∀ p ∈ T, p ∈ SPair.frY (spacing m n) S x ∧
      ¬ HexS (spacing m n) (1 / 50) (SPair.frY (spacing m n) S x) p) →
      c₀ * T.card ≤ P.dB S x := by
  classical
  obtain ⟨c₀, hc₀, hper⟩ := k2_per hn hm
  have ha := spacing_pos hn hm
  have he2 : 2 * Gen.e m n = siteSum m n (spacing m n) := by unfold Gen.e siteSum; ring
  refine ⟨c₀, hc₀, ?_⟩
  generalize spacing m n = a at *
  intro P hP0 S ι _ x hx T hT
  have hcst : P.cst = 0 := by unfold SPair.cst; rw [hP0, mul_zero]
  -- a bound for all points which matter
  obtain ⟨r, hr0, hrx, hrS, hrT⟩ : ∃ r : ℝ, 0 ≤ r ∧ (∀ i, ‖x i‖ ≤ r) ∧
      (∀ s ∈ S, ‖triPoint a s‖ ≤ r) ∧ ∀ p ∈ T, ‖p‖ ≤ r := by
    refine ⟨∑ i, ‖x i‖ + ∑ s ∈ S, ‖triPoint a s‖ + ∑ p ∈ T, ‖p‖, by positivity, fun i => ?_,
      fun s hs => ?_, fun p hp => ?_⟩
    · have := Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
      have h1 : 0 ≤ ∑ s ∈ S, ‖triPoint a s‖ := by positivity
      have h2 : 0 ≤ ∑ p ∈ T, ‖p‖ := by positivity
      linarith
    · have := Finset.single_le_sum (f := fun s => ‖triPoint a s‖) (fun i _ => norm_nonneg _) hs
      have h1 : 0 ≤ ∑ i, ‖x i‖ := by positivity
      have h2 : 0 ≤ ∑ p ∈ T, ‖p‖ := by positivity
      linarith
    · have := Finset.single_le_sum (f := fun p : Plane => ‖p‖) (fun i _ => norm_nonneg _) hp
      have h1 : 0 ≤ ∑ i, ‖x i‖ := by positivity
      have h2 : 0 ≤ ∑ s ∈ S, ‖triPoint a s‖ := by positivity
      linarith
  -- the limit
  have hlim : Tendsto (fun R : ℕ => 2 * P.dB S x + ∑ k, ∑ l, SPair.sgn S ι k * SPair.sgn S ι l *
      (Uper m n a R (SPair.spt a S x k - SPair.spt a S x l) -
        Gen.V m n ‖SPair.spt a S x k - SPair.spt a S x l‖)) atTop
      (𝓝 (2 * P.dB S x + ∑ k, ∑ l, SPair.sgn S ι k * SPair.sgn S ι l *
        (Gen.V m n ‖SPair.spt a S x k - SPair.spt a S x l‖ -
          Gen.V m n ‖SPair.spt a S x k - SPair.spt a S x l‖))) :=
    (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      ((tendsto_Uper hn hm ha _).sub_const _).const_mul _).const_add _
  simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero] at hlim
  suffices h : 2 * (c₀ * T.card) ≤ 2 * P.dB S x by linarith
  refine ge_of_tendsto hlim ?_
  obtain ⟨R0, hR0⟩ := exists_nat_gt ((2 * r + 4 * a) / a)
  filter_upwards [eventually_ge_atTop (max 1 R0)] with R hRR
  have hR : 0 < R := (le_max_left _ _).trans hRR
  have hRa : 2 * r + 4 * a < a * R := by
    have h1 : (R0 : ℝ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hRR
    rw [div_lt_iff₀ ha] at hR0
    nlinarith
  have hSF : S ⊆ blkR R := fun s hs => mem_blkR_of_norm ha (by linarith [hrS s hs])
  obtain ⟨C, e, hC, hpv⟩ := exists_per ha S x hx hr0 hrx hrS hR hRa
  have htot := sum_site hn hm ha S x hR hSF C e hC hpv
  have hcard := card_PIdx (ι := ι) hSF
  have hCc : (C.n : ℝ) = Fintype.card (PIdx S ι R) := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hexc : 2 * (C.n * (Gen.perEnergy m n C - Gen.e m n)) = 2 * P.dB S x +
      ∑ k, ∑ l, SPair.sgn S ι k * SPair.sgn S ι l * (Uper m n a R (SPair.spt a S x k - SPair.spt a S x l) -
        Gen.V m n ‖SPair.spt a S x k - SPair.spt a S x l‖) := by
    have hCn : (C.n : ℝ) ≠ 0 := by exact_mod_cast C.n_pos.ne'
    have h1 : 2 * (C.n * Gen.perEnergy m n C) = ∑ i, site C m n i := by
      rw [perEnergy_eq]; field_simp
    have h3 := P.dB_signed hn hm ha S x
    rw [hcst, add_zero] at h3
    have h4 : 2 * (C.n * (Gen.perEnergy m n C - Gen.e m n)) =
        2 * (C.n * Gen.perEnergy m n C) - C.n * (2 * Gen.e m n) := by ring
    rw [h4, h1, he2, htot, hCc, hcard, h3]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [← hexc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- the points of `T`
  have hnear := fun q hq => near_iff ha S x hrx hR hSF hRa C e hC hpv (q := q) hq
  have hCinj : Function.Injective C.pts := fun i j h => C.incongruent i j (by
    rw [h, sub_self]; exact zero_mem _)
  have hTc : (T.preimage C.pts hCinj.injOn).card = T.card := by
    rw [Finset.card_preimage]
    congr 1
    exact Finset.filter_true_of_mem fun p hp => (hnear p (by linarith [hrT p hp])).2 (hT p hp).1
  rw [← hTc]
  refine hper C _ fun i hi hh => ?_
  have hp := Finset.mem_preimage.mp hi
  refine (hT _ hp).2 (hh.congr_near ha le_rfl fun q hq => (hnear q ?_).1)
  have := norm_add_le (q - C.pts i) (C.pts i)
  rw [sub_add_cancel] at this
  linarith [hrT _ hp]

end

end LJ.Low
