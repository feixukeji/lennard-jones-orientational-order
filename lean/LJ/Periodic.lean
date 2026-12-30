import LJ.Energy
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Periodic configurations

Energy lower bound by Poisson summation, and uniqueness of the minimiser:
contacts and dual contacts force the density, the integrality of the difference group and
finally a reduced-basis argument identifying the triangular lattice.
-/

open scoped BigOperators

namespace LJ

open OAI.SharpPlanar (b b_pos b_sq hexNat Node)

/-! ### The reverse direction: the triangular lattice attains `e_tri` -/

lemma triPoint_add (a : ℝ) (p q : ℤ × ℤ) : triPoint a (p + q) = triPoint a p + triPoint a q := by
  ext i
  fin_cases i <;> simp [triPoint] <;> ring

lemma triPoint_zero (a : ℝ) : triPoint a 0 = 0 := by
  ext i
  fin_cases i <;> simp [triPoint]

lemma energy_of_optimal (C : PeriodicConfig) (h : IsOptimalTriangular C.carrier) :
    C.energy = eTri := by
  obtain ⟨φ, hφ⟩ := h
  have key : ∀ i, ∑' X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i}, V (dist (C.pts i) X.1) =
      2 * eTri := by
    intro i
    have hv : C.pts i ∈ C.carrier := ⟨i, by simp [PeriodicConfig.lattice]⟩
    rw [hφ] at hv
    obtain ⟨_, ⟨p0, rfl⟩, hp0⟩ := hv
    let F : NZ → {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i} := fun p =>
      ⟨φ (triPoint aLJ (p0 + p.1)), by
        refine ⟨?_, ?_⟩
        · rw [hφ]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
        · rw [← hp0]
          intro he
          have := triPoint_injective aLJ_pos.ne' (φ.injective he)
          exact p.2 (by simpa using this)⟩
    have hF : Function.Bijective F := by
      constructor
      · intro p q hpq
        have h1 := φ.injective (congrArg Subtype.val hpq)
        exact Subtype.ext (add_left_cancel (triPoint_injective aLJ_pos.ne' h1))
      · rintro ⟨X, hX, hne⟩
        rw [hφ] at hX
        obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hX
        refine ⟨⟨q - p0, ?_⟩, ?_⟩
        · intro h0
          rw [sub_eq_zero] at h0
          exact hne (by rw [h0, hp0])
        · refine Subtype.ext ?_
          change φ (triPoint aLJ (p0 + (q - p0))) = φ (triPoint aLJ q)
          rw [add_sub_cancel]
    rw [← (Equiv.ofBijective F hF).tsum_eq]
    have hterm : ∀ p : NZ, V (dist (C.pts i) ((Equiv.ofBijective F hF) p).1) =
        V ‖triPoint aLJ p.1‖ := by
      intro p
      change V (dist (C.pts i) (φ (triPoint aLJ (p0 + p.1)))) = _
      rw [← hp0, φ.dist_eq, dist_comm, dist_eq_norm, triPoint_add, add_sub_cancel_left]
    rw [tsum_congr hterm]
    unfold eTri
    ring
  unfold PeriodicConfig.energy
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (C.n : ℝ) ≠ 0 := by exact_mod_cast C.n_pos.ne'
  field_simp

/-! ### Normalised coordinates -/

section Config

variable (C : PeriodicConfig)

/-- Normalised points. -/
noncomputable def upt (i : Fin C.n) : Plane := lam⁻¹ • C.pts i

/-- Normalised period basis. -/
noncomputable def nbasis : Module.Basis (Fin 2) ℝ Plane :=
  C.basis.unitsSMul (fun _ => Units.mk0 lam⁻¹ (inv_ne_zero lam_pos.ne'))

lemma nbasis_apply (j : Fin 2) : nbasis C j = lam⁻¹ • C.basis j := by
  simp [nbasis, Module.Basis.unitsSMul_apply, Units.smul_def]

lemma lvec_nbasis (n : Fin 2 → ℤ) : lvec (nbasis C) n = lam⁻¹ • lvec C.basis n := by
  unfold lvec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [nbasis_apply, smul_comm]

lemma mem_lattice_iff (x : Plane) : x ∈ C.lattice ↔ ∃ n : Fin 2 → ℤ, lvec C.basis n = x := by
  unfold PeriodicConfig.lattice lvec
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr (fun n => ?_)
  simp_rw [Int.cast_smul_eq_zsmul]

lemma lvec_eq_zero_iff (B : Module.Basis (Fin 2) ℝ Plane) (n : Fin 2 → ℤ) :
    lvec B n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => (n j : ℝ)) h
    funext j
    exact_mod_cast this j
  · rintro rfl
    simp [lvec]

/-- Differences vanish only trivially. -/
lemma diff_eq_zero_iff (i j : Fin C.n) (n : Fin 2 → ℤ) :
    upt C j - upt C i + lvec (nbasis C) n = 0 ↔ j = i ∧ n = 0 := by
  have h0 : upt C j - upt C i + lvec (nbasis C) n =
      lam⁻¹ • (C.pts j - C.pts i + lvec C.basis n) := by
    rw [lvec_nbasis]; unfold upt; rw [smul_add, smul_sub]
  rw [h0, smul_eq_zero, or_iff_right (inv_ne_zero lam_pos.ne')]
  constructor
  · intro h
    have h1 : C.pts i - C.pts j = lvec C.basis n := by
      rw [← sub_eq_zero]
      have : C.pts i - C.pts j - lvec C.basis n = -(C.pts j - C.pts i + lvec C.basis n) := by
        abel
      rw [this, h, neg_zero]
    have h2 : i = j := C.incongruent i j
      (by rw [h1]; exact (mem_lattice_iff C _).mpr ⟨n, rfl⟩)
    subst h2
    rw [sub_self] at h1
    exact ⟨rfl, (lvec_eq_zero_iff _ _).mp h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp [lvec]

/-- `s_{ij}(n) = b |u_j - u_i + n|²`. -/
noncomputable def sval (i j : Fin C.n) (n : Fin 2 → ℤ) : ℝ :=
  b * ‖upt C j - upt C i + lvec (nbasis C) n‖ ^ 2

lemma sval_nonneg (i j : Fin C.n) (n : Fin 2 → ℤ) : 0 ≤ sval C i j n :=
  mul_nonneg b_pos.le (sq_nonneg _)

lemma sval_eq_zero_iff (i j : Fin C.n) (n : Fin 2 → ℤ) : sval C i j n = 0 ↔ j = i ∧ n = 0 := by
  unfold sval
  rw [mul_eq_zero, or_iff_right b_pos.ne', sq_eq_zero_iff, norm_eq_zero, diff_eq_zero_iff]

lemma V_dist_config (i j : Fin C.n) (n : Fin 2 → ℤ) :
    V (dist (C.pts i) (C.pts j + lvec C.basis n)) = W (sval C i j n) := by
  rw [V_dist_eq]
  unfold sval upt
  rw [lvec_nbasis, smul_add]
  congr 3
  congr 1
  abel

/-- Summability of the Lennard-Jones sum over one period class. -/
lemma summable_W_shift (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) :
    Summable (fun n : Fin 2 → ℤ => W (b * ‖x + lvec B n‖ ^ 2)) := by
  have sum_of : ∀ g : Plane → ℂ, QuadDecay g →
      Summable (fun n : Fin 2 → ℤ => g (x + lvec B n)) := by
    intro g hg
    obtain ⟨K, hK⟩ := prod_bound_of_decay B hg x
    refine Summable.of_norm_bounded (summable_prod_majorant.mul_left K) (fun n => ?_)
    have h := hK (icast n)
    rwa [toLp_mulVec_bmat] at h
  set ψ : Plane → ℂ := fun z => if b * ‖z‖ ^ 2 ≤ 1 then 1 else 0 with hψ
  set φ : ℝ → ℝ := fun s => if s ≤ 1 then 0 else W s with hφ
  have hb0 := b_pos
  have hψd : QuadDecay ψ := by
    refine ⟨(1 + 1 / b) ^ 2, fun z => ?_⟩
    rw [le_div_iff₀ (by positivity)]
    simp only [hψ]
    split
    · rename_i h
      rw [norm_one, one_mul]
      have h1 : ‖z‖ ^ 2 ≤ 1 / b := by
        rw [le_div_iff₀ hb0, mul_comm]; exact h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · rw [norm_zero, zero_mul]; positivity
  have hφd : ∃ K, 0 ≤ K ∧ ∀ s, 0 ≤ s → |φ s| ≤ K / (1 + s) ^ 3 := by
    have ha : 0 < (aLJ ^ 12)⁻¹ := inv_pos.mpr (pow_pos aLJ_pos 12)
    have hc : 0 < (aLJ ^ 6)⁻¹ := inv_pos.mpr (pow_pos aLJ_pos 6)
    refine ⟨8 * ((aLJ ^ 12)⁻¹ + 2 * (aLJ ^ 6)⁻¹), by positivity, fun s hs => ?_⟩
    simp only [hφ]
    split
    · rw [abs_zero]; positivity
    · rename_i h
      have h1 : 1 < s := not_le.mp h
      have hs0 : 0 < s := by linarith
      have h3 : (1 + s) ^ 3 ≤ 8 * s ^ 3 := by
        calc (1 + s) ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          _ = 8 * s ^ 3 := by ring
      have h6 : (s ^ 6)⁻¹ ≤ (s ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ h1.le (by norm_num))
      have hW : |W s| ≤ ((aLJ ^ 12)⁻¹ + 2 * (aLJ ^ 6)⁻¹) * (s ^ 3)⁻¹ := by
        rw [W_eq]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h6 ha.le) le_rfl
      refine hW.trans ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left h3
        (by positivity : 0 ≤ (aLJ ^ 12)⁻¹ + 2 * (aLJ ^ 6)⁻¹)
      linarith
  obtain ⟨K, hK0, hK⟩ := hφd
  have h1 := sum_of _ (RadialPair.quad_of_bound (h := φ) hK0 hK)
  have h2 := sum_of ψ hψd
  have hfin : {n : Fin 2 → ℤ | b * ‖x + lvec B n‖ ^ 2 ≤ 1}.Finite := by
    have h3 := h2.tendsto_cofinite_zero
    have h4 := (h3.norm).eventually_lt_const (u := 1 / 2) (by norm_num)
    rw [Filter.eventually_cofinite] at h4
    refine h4.subset (fun n hn => ?_)
    simp only [Set.mem_setOf_eq, hψ] at hn ⊢
    rw [if_pos hn]
    norm_num
  have h5 : Summable (fun n : Fin 2 → ℤ => φ (b * ‖x + lvec B n‖ ^ 2)) :=
    Complex.summable_ofReal.mp h1
  have h6 : Summable (fun n : Fin 2 → ℤ =>
      W (b * ‖x + lvec B n‖ ^ 2) - φ (b * ‖x + lvec B n‖ ^ 2)) := by
    refine summable_of_hasFiniteSupport (hfin.subset (fun n hn => ?_))
    rw [Function.mem_support] at hn
    by_contra h
    have h' : ¬ b * ‖x + lvec B n‖ ^ 2 ≤ 1 := h
    exact hn (by simp only [hφ]; rw [if_neg h', sub_self])
  exact (h5.add h6).congr (fun n => by ring)

/-- The sum around one point: it converges absolutely and splits into period classes. -/
lemma pointsum (i : Fin C.n) :
    Summable (fun X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i} => V (dist (C.pts i) X.1)) ∧
    ∑' X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i}, V (dist (C.pts i) X.1) =
      ∑ j, ∑' n : Fin 2 → ℤ, W (sval C i j n) := by
  set S : Set (Fin C.n × (Fin 2 → ℤ)) := {p | p ≠ (i, 0)} with hS
  have hmem : ∀ p : S, C.pts p.1.1 + lvec C.basis p.1.2 ∈ C.carrier ∧
      C.pts p.1.1 + lvec C.basis p.1.2 ≠ C.pts i := by
    rintro ⟨⟨j, n⟩, hp⟩
    refine ⟨⟨j, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]; exact (mem_lattice_iff C _).mpr ⟨n, rfl⟩
    · intro he
      have h1 : sval C i j n = 0 := by
        have h2 := (diff_eq_zero_iff C i j n)
        have h3 : upt C j - upt C i + lvec (nbasis C) n = 0 := by
          rw [lvec_nbasis]; unfold upt
          rw [← smul_sub, ← smul_add]
          have : C.pts j - C.pts i + lvec C.basis n = 0 := by
            rw [show C.pts j - C.pts i + lvec C.basis n =
              (C.pts j + lvec C.basis n) - C.pts i by abel, he, sub_self]
          rw [this, smul_zero]
        unfold sval
        rw [h3, norm_zero]; ring
      obtain ⟨hj, hn⟩ := (sval_eq_zero_iff C i j n).mp h1
      exact hp (by rw [hj, hn])
  let F : S → {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i} := fun p =>
    ⟨C.pts p.1.1 + lvec C.basis p.1.2, hmem p⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨j, n⟩, hp⟩ ⟨⟨k, m⟩, hq⟩ h
      have h1 : C.pts j + lvec C.basis n = C.pts k + lvec C.basis m := congrArg Subtype.val h
      have h2 : C.pts j - C.pts k = lvec C.basis (m - n) := by
        have : lvec C.basis (m - n) = lvec C.basis m - lvec C.basis n := by
          unfold lvec
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun l _ => by
            simp only [Pi.sub_apply, Int.cast_sub, sub_smul])
        rw [this, sub_eq_sub_iff_add_eq_add, add_comm (lvec C.basis m)]
        exact h1
      have h3 : j = k := C.incongruent j k
        (by rw [h2]; exact (mem_lattice_iff C _).mpr ⟨_, rfl⟩)
      subst h3
      rw [sub_self] at h2
      have h4 := (lvec_eq_zero_iff _ _).mp h2.symm
      rw [sub_eq_zero] at h4
      subst h4
      rfl
    · rintro ⟨X, ⟨j, hj⟩, hne⟩
      obtain ⟨n, hn⟩ := (mem_lattice_iff C _).mp hj
      have hX : X = C.pts j + lvec C.basis n := by rw [hn]; abel
      refine ⟨⟨(j, n), ?_⟩, Subtype.ext hX.symm⟩
      intro h
      simp only [Prod.mk.injEq] at h
      apply hne
      rw [hX, h.1, h.2]
      simp [lvec]
  have hterm : ∀ p : S, V (dist (C.pts i) ((Equiv.ofBijective F hF) p).1) =
      W (sval C i p.1.1 p.1.2) := fun p => V_dist_config C i p.1.1 p.1.2
  have hall : Summable (fun p : Fin C.n × (Fin 2 → ℤ) => W (sval C i p.1 p.2)) := by
    have hj : ∀ j, Summable (fun n => W (sval C i j n)) := fun j =>
      summable_W_shift (nbasis C) (upt C j - upt C i)
    have habs : Summable (fun p : Fin C.n × (Fin 2 → ℤ) => |W (sval C i p.1 p.2)|) := by
      refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
        ⟨fun j => (hj j).abs, Summable.of_finite⟩
    exact habs.of_abs
  have h0 : W (sval C i i 0) = 0 := by
    have : sval C i i 0 = 0 := (sval_eq_zero_iff C i i 0).mpr ⟨rfl, rfl⟩
    rw [this, W_zero]
  have h1 : ∑' p : S, W (sval C i p.1.1 p.1.2) =
      ∑' p : Fin C.n × (Fin 2 → ℤ), W (sval C i p.1 p.2) := by
    refine tsum_subtype_eq_of_support_subset
      (f := fun p : Fin C.n × (Fin 2 → ℤ) => W (sval C i p.1 p.2)) (s := S) (fun p hp => ?_)
    intro h
    exact hp (by rw [h]; exact h0)
  refine ⟨?_, ?_⟩
  · refine (Equiv.ofBijective F hF).summable_iff.mp ?_
    exact (hall.subtype S).congr (fun p => (hterm p).symm)
  · rw [← (Equiv.ofBijective F hF).tsum_eq, tsum_congr hterm, h1, hall.tsum_prod, tsum_fintype]

/-- The energy as a sum over period classes. -/
lemma energy_eq_sum :
    C.energy = (2 * (C.n : ℝ))⁻¹ *
      ∑ i, ∑ j, ∑' n : Fin 2 → ℤ, W (sval C i j n) := by
  unfold PeriodicConfig.energy
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (pointsum C i).2)

/-! ### The difference group -/

/-- Reduced basis of a discrete rank-two group whose squared norms are integers, and the index
estimate: the heart of the uniqueness statement.

`Γ` contains the lattice of `B`, has `b|γ|² ∈ ℤ`, and `N` elements `d j` of `Γ` are pairwise
incongruent modulo the lattice of `B`, where `covol B = N`. -/
lemma triangular_of_integral (Γ : AddSubgroup Plane) (B : Module.Basis (Fin 2) ℝ Plane)
    {N : ℕ} (hN : 0 < N) (hBΓ : ∀ n, lvec B n ∈ Γ)
    (hint : ∀ γ ∈ Γ, ∃ m : ℤ, b * ‖γ‖ ^ 2 = m)
    (d : Fin N → Plane) (hd : ∀ j, d j ∈ Γ) (hinc : ∀ j k n, d j - d k = lvec B n → j = k)
    (hcov : covol B = N) :
    ∃ u w : Plane, b * ‖u‖ ^ 2 = 1 ∧ b * ‖w‖ ^ 2 = 1 ∧ b * inner ℝ u w = 1 / 2 ∧
      (∀ γ, γ ∈ Γ ↔ ∃ p q : ℤ, γ = (p : ℝ) • u + (q : ℝ) • w) ∧
      (∀ γ ∈ Γ, ∃ j n, γ = d j + lvec B n) := by
  have hb := b_pos
  -- `Γ` is a lattice
  set L : Submodule ℤ Plane := Γ.toIntSubmodule with hL
  have hmemL : ∀ γ, γ ∈ L ↔ γ ∈ Γ := fun γ => Iff.rfl
  have hsmall : ∀ γ ∈ Γ, γ ≠ 0 → 1 ≤ b * ‖γ‖ ^ 2 := by
    intro γ hγ h0
    obtain ⟨m, hm⟩ := hint γ hγ
    have h1 : 0 < b * ‖γ‖ ^ 2 := mul_pos hb (pow_pos (norm_pos_iff.mpr h0) 2)
    rw [hm] at h1 ⊢
    have : 0 < m := by exact_mod_cast h1
    exact_mod_cast this
  have hdisc : DiscreteTopology L := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    rw [Metric.isOpen_singleton_iff]
    refine ⟨1, one_pos, fun γ hγ => ?_⟩
    by_contra h0
    have h1 : (γ : Plane) ≠ 0 := fun h => h0 (Subtype.ext h)
    have h2 := hsmall γ.1 γ.2 h1
    rw [Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right] at hγ
    have h3 : ‖(γ : Plane)‖ ^ 2 < 1 := by
      have := pow_lt_pow_left₀ hγ (norm_nonneg _) two_ne_zero
      simpa using this
    have h4 : b ≤ 1 := RadialPair.b_le_one
    nlinarith [norm_nonneg (γ : Plane)]
  have hBL : ∀ j, B j ∈ Γ := by
    intro j
    have := hBΓ (Pi.single j 1)
    have h : lvec B (Pi.single j 1) = B j := by
      unfold lvec
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    rwa [h] at this
  have hzl : IsZLattice ℝ L := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← B.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact hBL j
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hrank : Module.finrank ℤ L = 2 := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  set e : Module.Basis (Fin 2) ℤ L := Module.finBasisOfFinrankEq ℤ L hrank with he
  set e0 : Plane := (e 0 : Plane) with he0
  set e1 : Plane := (e 1 : Plane) with he1
  have he0Γ : e0 ∈ Γ := (e 0).2
  have he1Γ : e1 ∈ Γ := (e 1).2
  have hcomb : ∀ p q : ℤ, p • e0 + q • e1 ∈ Γ := fun p q =>
    add_mem (zsmul_mem he0Γ p) (zsmul_mem he1Γ q)
  have hgen : ∀ γ ∈ Γ, ∃ p q : ℤ, γ = p • e0 + q • e1 := by
    intro γ hγ
    refine ⟨e.repr ⟨γ, hγ⟩ 0, e.repr ⟨γ, hγ⟩ 1, ?_⟩
    have h := e.sum_repr ⟨γ, hγ⟩
    rw [Fin.sum_univ_two] at h
    have := congrArg (fun z : L => (z : Plane)) h
    simpa using this.symm
  have hli : ∀ p q : ℤ, p • e0 + q • e1 = 0 → p = 0 ∧ q = 0 := by
    intro p q h
    have h1 : p • e 0 + q • e 1 = 0 := Subtype.ext (by simpa using h)
    have h2 := Fintype.linearIndependent_iff.mp e.linearIndependent ![p, q]
      (by simpa [Fin.sum_univ_two] using h1)
    exact ⟨h2 0, h2 1⟩
  -- the shortest nonzero vector
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ γ ∈ Γ, b * ‖γ‖ ^ 2 = m := by
    have h0 : B 0 ≠ 0 := B.ne_zero 0
    obtain ⟨m, hm⟩ := hint _ (hBL 0)
    have h1 := hsmall _ (hBL 0) h0
    rw [hm] at h1
    have h2 : 0 < m := by
      have : (1 : ℤ) ≤ m := by exact_mod_cast h1
      omega
    refine ⟨m.toNat, by omega, B 0, hBL 0, ?_⟩
    rw [hm]
    exact_mod_cast (Int.toNat_of_nonneg h2.le).symm
  classical
  set m0 := Nat.find hex with hm0
  obtain ⟨hm0pos, u, huΓ, hu⟩ := Nat.find_spec hex
  rw [← hm0] at hm0pos hu
  have hmin : ∀ γ ∈ Γ, γ ≠ 0 → (m0 : ℝ) ≤ b * ‖γ‖ ^ 2 := by
    intro γ hγ h0
    obtain ⟨m, hm⟩ := hint γ hγ
    have h1 := hsmall γ hγ h0
    rw [hm] at h1
    have h2 : (1 : ℤ) ≤ m := by exact_mod_cast h1
    have h3 : (m.toNat : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    have h4 : m0 ≤ m.toNat := by
      refine Nat.find_min' hex ⟨by omega, γ, hγ, ?_⟩
      rw [hm, h3]
    rw [hm, ← h3]
    exact_mod_cast h4
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    have : (0 : ℝ) < m0 := by exact_mod_cast hm0pos
    nlinarith
  obtain ⟨α, β, hαβ⟩ := hgen u huΓ
  -- `u` is primitive
  have hg : Int.gcd α β = 1 := by
    set g := Int.gcd α β with hgdef
    have hg0 : g ≠ 0 := by
      intro h
      obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp h
      apply hu0
      rw [hαβ, h1, h2]; simp
    obtain ⟨α', hα'⟩ := Int.gcd_dvd_left α β
    obtain ⟨β', hβ'⟩ := Int.gcd_dvd_right α β
    rw [← hgdef] at hα' hβ'
    set u' := α' • e0 + β' • e1 with hu'
    have hug : u = (g : ℤ) • u' := by
      rw [hαβ, hu', smul_add, smul_smul, smul_smul, ← hα', ← hβ']
    have hu'0 : u' ≠ 0 := by
      intro h; apply hu0; rw [hug, h, smul_zero]
    have h1 := hmin u' (hcomb _ _) hu'0
    have h2 : b * ‖u‖ ^ 2 = (g : ℝ) ^ 2 * (b * ‖u'‖ ^ 2) := by
      rw [hug, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      push_cast; ring
    rw [hu] at h2
    have h3 : (g : ℝ) ^ 2 * m0 ≤ m0 := by
      calc (g : ℝ) ^ 2 * m0 ≤ (g : ℝ) ^ 2 * (b * ‖u'‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = m0 := h2.symm
    have h4 : (0 : ℝ) < m0 := by exact_mod_cast hm0pos
    have h5 : (g : ℝ) ^ 2 ≤ 1 := by
      by_contra h
      rw [not_le] at h
      nlinarith
    have h6 : (g : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    have h7 : g ≤ 1 := by exact_mod_cast h6
    omega
  have hbez : α * Int.gcdA α β + β * Int.gcdB α β = 1 := by
    have := Int.gcd_eq_gcd_ab α β
    rw [hg] at this
    exact_mod_cast this.symm
  set x := Int.gcdA α β with hx
  set y := Int.gcdB α β with hy
  set w0 := (-y) • e0 + x • e1 with hw0
  set k : ℤ := round (b * inner ℝ u w0 / m0) with hk
  set w := w0 - k • u with hw
  have hw0Γ : w0 ∈ Γ := hcomb _ _
  have hwΓ : w ∈ Γ := sub_mem hw0Γ (zsmul_mem huΓ k)
  have hm0r : (0 : ℝ) < m0 := by exact_mod_cast hm0pos
  have he0uw : e0 = (x - β * k) • u + (-β) • w := by
    rw [hw, hw0, hαβ]
    match_scalars
    · linear_combination (-1 : ℤ) * hbez
    · ring
  have he1uw : e1 = (y + α * k) • u + α • w := by
    rw [hw, hw0, hαβ]
    match_scalars
    · linear_combination (-1 : ℤ) * hbez
    · ring
  have hspan : ∀ γ, γ ∈ Γ ↔ ∃ p q : ℤ, γ = (p : ℝ) • u + (q : ℝ) • w := by
    intro γ
    simp only [Int.cast_smul_eq_zsmul]
    constructor
    · intro hγ
      obtain ⟨p, q, hpq⟩ := hgen γ hγ
      refine ⟨p * (x - β * k) + q * (y + α * k), p * (-β) + q * α, ?_⟩
      rw [hpq, he0uw, he1uw]
      module
    · rintro ⟨p, q, rfl⟩
      exact add_mem (zsmul_mem huΓ p) (zsmul_mem hwΓ q)
  have hw0ne : w ≠ 0 := by
    intro h
    have h0 : e0 = (x - β * k) • u := by
      have := he0uw; rw [h, smul_zero, add_zero] at this; exact this
    have h1 : e1 = (y + α * k) • u := by
      have := he1uw; rw [h, smul_zero, add_zero] at this; exact this
    have h2 := hli (y + α * k) (-(x - β * k)) (by
      conv_lhs => rw [h0, h1]
      module)
    have h3 : (x - β * k) = 0 := neg_eq_zero.mp h2.2
    have h4 : e0 = 0 := by rw [h0, h3, zero_smul]
    have h5 := (hli 1 0 (by rw [h4]; simp)).1
    exact one_ne_zero h5
  have hred : |b * inner ℝ u w| ≤ (m0 : ℝ) / 2 := by
    have h1 : b * inner ℝ u w = b * inner ℝ u w0 - k * m0 := by
      rw [hw, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← hu]
      ring
    have h2 := abs_sub_round (b * inner ℝ u w0 / m0)
    rw [← hk] at h2
    have h3 : b * inner ℝ u w0 - k * m0 = (b * inner ℝ u w0 / m0 - k) * m0 := by
      field_simp
    rw [h1, h3, abs_mul, abs_of_pos hm0r]
    have := mul_le_mul_of_nonneg_right h2 hm0r.le
    linarith
  have hwmin := hmin w hwΓ hw0ne
  -- coordinates of the periods
  have hB : ∀ j, ∃ p q : ℤ, B j = (p : ℝ) • u + (q : ℝ) • w := fun j => (hspan _).mp (hBL j)
  choose P Q hPQ using hB
  set K : Matrix (Fin 2) (Fin 2) ℤ := !![P 0, P 1; Q 0, Q 1] with hK
  set E : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, w 0; u 1, w 1] with hE
  have hfac : bmat B = E * K.map (fun z : ℤ => (z : ℝ)) := by
    ext i j
    have h := congrArg (fun v : Plane => v i) (hPQ j)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    change B j i = _
    rw [h, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hE, hK, mul_comm]
  have hdet : (bmat B).det = E.det * (K.det : ℝ) := by
    rw [hfac, Matrix.det_mul]
    congr 1
    exact ((Int.castRingHom ℝ).map_det K).symm
  have hKne : K.det ≠ 0 := by
    intro h
    apply det_bmat_ne_zero B
    rw [hdet, h, Int.cast_zero, mul_zero]
  -- Gram determinant
  have hgram : E.det ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 - (inner ℝ u w) ^ 2 := by
    rw [hE, Matrix.det_fin_two_of, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  have hgram' : (b * E.det) ^ 2 =
      (b * ‖u‖ ^ 2) * (b * ‖w‖ ^ 2) - (b * inner ℝ u w) ^ 2 := by
    rw [mul_pow, hgram]; ring
  rw [hu] at hgram'
  have hsq : (b * inner ℝ u w) ^ 2 ≤ ((m0 : ℝ) / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
  have hbsq : b ^ 2 = 3 / 4 := b_sq
  have hm01 : (1 : ℝ) ≤ m0 := by exact_mod_cast hm0pos
  have hE1 : 1 ≤ E.det ^ 2 := by
    have h1 : (m0 : ℝ) * m0 ≤ m0 * (b * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hwmin hm0r.le
    rw [mul_pow, hbsq] at hgram'
    nlinarith
  have hEabs : 1 ≤ |E.det| := by
    rw [← sq_abs] at hE1
    nlinarith [abs_nonneg E.det]
  -- the index
  set f : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLin' K with hf
  have hfinj : Function.Injective f := by
    rw [hf, ← LinearMap.ker_eq_bot, Matrix.ker_toLin'_eq_bot_iff]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hKne hv
  set M := LinearMap.range f with hM
  set bM : Module.Basis (Fin 2) ℤ M :=
    (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.ofInjective f hfinj) with hbM
  have hindex : K.det.natAbs = Nat.card ((Fin 2 → ℤ) ⧸ M) := by
    rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin 2)) M bM]
    congr 1
    have : ((↑) ∘ bM : Fin 2 → (Fin 2 → ℤ)) = fun j => f (Pi.basisFun ℤ (Fin 2) j) := by
      funext j
      simp [hbM]
      rfl
    rw [this, Module.Basis.det_apply]
    have h2 : (Pi.basisFun ℤ (Fin 2)).toMatrix (fun j => f (Pi.basisFun ℤ (Fin 2) j)) = K := by
      ext i j
      simp [Module.Basis.toMatrix_apply, hf]
    rw [h2]
  have hfinQ : Finite ((Fin 2 → ℤ) ⧸ M) := by
    apply Nat.finite_of_card_ne_zero
    rw [← hindex]
    exact Int.natAbs_ne_zero.mpr hKne
  have hdc : ∀ j, ∃ c : Fin 2 → ℤ, d j = (c 0 : ℝ) • u + (c 1 : ℝ) • w := by
    intro j
    obtain ⟨p, q, h⟩ := (hspan _).mp (hd j)
    exact ⟨![p, q], by simpa using h⟩
  choose c hc using hdc
  have hlK : ∀ n : Fin 2 → ℤ, lvec B n =
      ((f n) 0 : ℝ) • u + ((f n) 1 : ℝ) • w := by
    intro n
    have h0 : (f n) 0 = P 0 * n 0 + P 1 * n 1 := by
      simp [hf, hK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (f n) 1 = Q 0 * n 0 + Q 1 * n 1 := by
      simp [hf, hK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    unfold lvec
    rw [Fin.sum_univ_two, hPQ 0, hPQ 1, h0, h1]
    push_cast
    module
  have hinjQ : Function.Injective (fun j => (Submodule.Quotient.mk (c j) : (Fin 2 → ℤ) ⧸ M)) := by
    intro j l h
    rw [Submodule.Quotient.eq] at h
    obtain ⟨n, hn⟩ := h
    refine hinc j l n ?_
    rw [hlK, hn, hc j, hc l]
    simp only [Pi.sub_apply, Int.cast_sub]
    module
  have hle : N ≤ K.det.natAbs := by
    rw [hindex]
    have := Nat.card_le_card_of_injective _ hinjQ
    simpa using this
  have hprod : |E.det| * (K.det.natAbs : ℝ) = N := by
    rw [← hcov]
    unfold covol
    rw [hdet, abs_mul, Nat.cast_natAbs, Int.cast_abs]
  have hle' : (N : ℝ) ≤ (K.det.natAbs : ℝ) := by exact_mod_cast hle
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hE_one : |E.det| = 1 := by
    refine le_antisymm ?_ hEabs
    by_contra h
    rw [not_le] at h
    have : (N : ℝ) < |E.det| * (K.det.natAbs : ℝ) := by
      calc (N : ℝ) < |E.det| * N := lt_mul_of_one_lt_left hNr h
        _ ≤ |E.det| * (K.det.natAbs : ℝ) := mul_le_mul_of_nonneg_left hle' (abs_nonneg _)
    linarith
  have hKN : K.det.natAbs = N := by
    rw [hE_one, one_mul] at hprod
    exact_mod_cast hprod
  have hEsq : E.det ^ 2 = 1 := by rw [← sq_abs, hE_one, one_pow]
  -- values
  rw [mul_pow, hbsq, hEsq, mul_one] at hgram'
  have hm0eq : (m0 : ℝ) = 1 := by
    refine le_antisymm ?_ hm01
    have h1 : (m0 : ℝ) * m0 ≤ m0 * (b * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hwmin hm0r.le
    have h2 : (m0 : ℝ) * m0 ≤ 1 := by linear_combination (4 / 3 : ℝ) * h1 + (4 / 3 : ℝ) * hsq - (4 / 3 : ℝ) * hgram'
    nlinarith only [h2, hm01]
  rw [hm0eq] at hgram' hwmin hred
  rw [hm0eq] at hu
  have hw1 : b * ‖w‖ ^ 2 = 1 := by
    refine le_antisymm ?_ hwmin
    have : (b * inner ℝ u w) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
    linarith
  have hip : (b * inner ℝ u w) ^ 2 = (1 / 2) ^ 2 := by
    rw [hw1] at hgram'; linarith
  -- surjectivity onto the quotient
  have hsurj : Function.Surjective
      (fun j => (Submodule.Quotient.mk (c j) : (Fin 2 → ℤ) ⧸ M)) := by
    refine ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinjQ, ?_⟩).2
    rw [← hindex, hKN]
    simp
  have hcover : ∀ γ ∈ Γ, ∃ j n, γ = d j + lvec B n := by
    intro γ hγ
    obtain ⟨p, q, hpq⟩ := (hspan γ).mp hγ
    obtain ⟨j, hj⟩ := hsurj (Submodule.Quotient.mk ![p, q])
    rw [eq_comm, Submodule.Quotient.eq] at hj
    obtain ⟨n, hn⟩ := hj
    refine ⟨j, n, ?_⟩
    rw [hlK, hn, hpq, hc j]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub]
    module
  -- orient `w`
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hip with h | h
  · exact ⟨u, w, hu, hw1, h, hspan, hcover⟩
  · refine ⟨u, -w, hu, by rwa [norm_neg], by rw [inner_neg_right, mul_neg, h, neg_neg],
      fun γ => ?_, hcover⟩
    rw [hspan γ]
    constructor
    · rintro ⟨p, q, hpq⟩
      exact ⟨p, -q, by rw [hpq]; push_cast; module⟩
    · rintro ⟨p, q, hpq⟩
      exact ⟨p, -q, by rw [hpq]; push_cast; module⟩

/-! ### Assembly -/

lemma dvec_eq_zero_iff (B : Module.Basis (Fin 2) ℝ Plane) (k : Fin 2 → ℤ) :
    dvec B k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext j
    have h1 := inner_dvec B k (Pi.single j 1)
    rw [h, inner_zero_right] at h1
    rw [Finset.sum_eq_single j] at h1
    · simp only [Pi.single_eq_same, mul_one] at h1
      exact_mod_cast h1.symm
    · intro l _ hl
      simp [hl]
    · simp
  · rintro rfl
    unfold dvec
    have : icast (0 : Fin 2 → ℤ) = 0 := by
      funext i; simp [icast]
    rw [this, Matrix.mulVec_zero]
    rfl

/-- Lower bound and contact conditions. -/
lemma lower_and_contacts (D : AuxData) :
    eTri ≤ C.energy ∧ (C.energy = eTri →
      (∀ i j n, ¬(j = i ∧ n = 0) → ∃ m : Node, sval C i j n = (m.val : ℝ)) ∧
      (∀ k : Fin 2 → ℤ, k ≠ 0 →
        RadialPair.sfac (upt C) (dvec (nbasis C) k) = 0 ∨
          ∃ m : Node, b * ‖dvec (nbasis C) k‖ ^ 2 = (m.val : ℝ))) := by
  classical
  obtain ⟨hfs, hgs, hpp⟩ := D.main.periodic_poisson (nbasis C) (upt C)
  have hWs : ∀ i j, Summable (fun n => W (sval C i j n)) := fun i j =>
    summable_W_shift (nbasis C) (upt C j - upt C i)
  have hfs' : ∀ i j, Summable (fun n => D.main.f (sval C i j n)) := hfs
  set δ : Fin C.n → Fin C.n → (Fin 2 → ℤ) → ℝ := fun i j n =>
    if j = i ∧ n = 0 then 0 else W (sval C i j n) - D.main.f (sval C i j n) with hδ
  have hδ0 : ∀ i j n, 0 ≤ δ i j n := by
    intro i j n
    simp only [hδ]
    split
    · exact le_rfl
    · rename_i h
      have h1 : 0 < sval C i j n :=
        lt_of_le_of_ne (sval_nonneg C i j n) (Ne.symm (mt (sval_eq_zero_iff C i j n).mp h))
      exact sub_nonneg.mpr (D.le_W _ h1)
  have hsplit : ∀ i j n, W (sval C i j n) =
      D.main.f (sval C i j n) + δ i j n + (if j = i ∧ n = 0 then 2 * eTri else 0) := by
    intro i j n
    simp only [hδ]
    by_cases h : j = i ∧ n = 0
    · rw [if_pos h, if_pos h, (sval_eq_zero_iff C i j n).mpr h, W_zero, D.f_zero]
      ring
    · rw [if_neg h, if_neg h]; ring
  have hcorr : ∀ i j : Fin C.n, HasSum (fun n : Fin 2 → ℤ => if j = i ∧ n = 0 then 2 * eTri else 0)
      (if j = i then 2 * eTri else 0) := by
    intro i j
    by_cases h : j = i
    · simp only [h, true_and, if_true]
      exact hasSum_ite_eq (0 : Fin 2 → ℤ) (2 * eTri)
    · simp only [h, false_and, if_false]
      exact hasSum_zero
  have hδs : ∀ i j, Summable (δ i j) := by
    intro i j
    refine (((hWs i j).sub (hfs' i j)).sub (hcorr i j).summable).congr (fun n => ?_)
    rw [hsplit i j n]; ring
  have htsum : ∀ i j, ∑' n, W (sval C i j n) =
      ∑' n, D.main.f (sval C i j n) + ∑' n, δ i j n + (if j = i then 2 * eTri else 0) := by
    intro i j
    rw [tsum_congr (hsplit i j), ((hfs' i j).add (hδs i j)).tsum_add (hcorr i j).summable,
      (hfs' i j).tsum_add (hδs i j), (hcorr i j).tsum_eq]
  set Fs := ∑ i, ∑ j, ∑' n, D.main.f (sval C i j n) with hFs
  set Ds := ∑ i, ∑ j, ∑' n, δ i j n with hDs
  have hcount : ∑ i : Fin C.n, ∑ j : Fin C.n, (if j = i then 2 * eTri else 0) =
      (C.n : ℝ) * (2 * eTri) := by
    simp [Finset.sum_ite_eq']
  have hE : C.energy = (2 * (C.n : ℝ))⁻¹ * (Fs + Ds) + eTri := by
    rw [energy_eq_sum]
    simp_rw [htsum, Finset.sum_add_distrib]
    rw [hcount, ← hFs, ← hDs]
    have : (C.n : ℝ) ≠ 0 := by exact_mod_cast C.n_pos.ne'
    field_simp
  have hgnn : ∀ k : Fin 2 → ℤ, 0 ≤ D.main.g (b * ‖dvec (nbasis C) k‖ ^ 2) *
      Complex.normSq (RadialPair.sfac (upt C) (dvec (nbasis C) k)) := fun k =>
    mul_nonneg (D.g_nonneg _ (mul_nonneg b_pos.le (sq_nonneg _))) (Complex.normSq_nonneg _)
  have hFs0 : 0 ≤ Fs := by
    have : Fs = (covol (nbasis C))⁻¹ * ∑' k : Fin 2 → ℤ,
        D.main.g (b * ‖dvec (nbasis C) k‖ ^ 2) *
          Complex.normSq (RadialPair.sfac (upt C) (dvec (nbasis C) k)) := hpp
    rw [this]
    exact mul_nonneg (inv_nonneg.mpr (covol_pos _).le) (tsum_nonneg hgnn)
  have hDs0 : 0 ≤ Ds :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => tsum_nonneg (hδ0 i j)
  have hn : (0 : ℝ) < (2 * (C.n : ℝ))⁻¹ := by
    have : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
    positivity
  refine ⟨?_, fun heq => ?_⟩
  · rw [hE]
    have := mul_nonneg hn.le (add_nonneg hFs0 hDs0)
    linarith
  have hsum0 : Fs + Ds = 0 := by
    have h1 : (2 * (C.n : ℝ))⁻¹ * (Fs + Ds) = 0 := by rw [hE] at heq; linarith
    exact (mul_eq_zero.mp h1).resolve_left hn.ne'
  have hF00 : Fs = 0 := by linarith
  have hD00 : Ds = 0 := by linarith
  constructor
  · intro i j n hne
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => tsum_nonneg (hδ0 i j))).mp hD00 i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => tsum_nonneg (hδ0 i j))).mp h1 j
      (Finset.mem_univ _)
    have h3 : δ i j n = 0 := by
      have h4 := (hδs i j).le_tsum n (fun m _ => hδ0 i j m)
      rw [h2] at h4
      exact le_antisymm h4 (hδ0 i j n)
    simp only [hδ, if_neg hne] at h3
    have hpos : 0 < sval C i j n :=
      lt_of_le_of_ne (sval_nonneg C i j n) (Ne.symm (mt (sval_eq_zero_iff C i j n).mp hne))
    exact D.eq_W _ hpos (by linarith)
  · intro k hk
    have h1 : ∑' k : Fin 2 → ℤ, D.main.g (b * ‖dvec (nbasis C) k‖ ^ 2) *
        Complex.normSq (RadialPair.sfac (upt C) (dvec (nbasis C) k)) = 0 := by
      have : Fs = (covol (nbasis C))⁻¹ * ∑' k : Fin 2 → ℤ,
          D.main.g (b * ‖dvec (nbasis C) k‖ ^ 2) *
            Complex.normSq (RadialPair.sfac (upt C) (dvec (nbasis C) k)) := hpp
      rw [hF00] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (inv_ne_zero (covol_pos _).ne')
    have h2 : D.main.g (b * ‖dvec (nbasis C) k‖ ^ 2) *
        Complex.normSq (RadialPair.sfac (upt C) (dvec (nbasis C) k)) = 0 := by
      have h3 := hgs.le_tsum k (fun m _ => hgnn m)
      rw [h1] at h3
      exact le_antisymm h3 (hgnn k)
    rcases mul_eq_zero.mp h2 with h | h
    · have hpos : 0 < b * ‖dvec (nbasis C) k‖ ^ 2 :=
        mul_pos b_pos (pow_pos (norm_pos_iff.mpr (mt (dvec_eq_zero_iff _ _).mp hk)) 2)
      exact Or.inr (D.g_zero _ hpos h)
    · exact Or.inl (Complex.normSq_eq_zero.mp h)

/-- The density identity: a minimiser has normalised covolume equal to its number of points. -/
lemma covol_of_contacts (D : AuxData)
    (h1 : ∀ i j n, ¬(j = i ∧ n = 0) → ∃ m : Node, sval C i j n = (m.val : ℝ))
    (h2 : ∀ k : Fin 2 → ℤ, k ≠ 0 →
      RadialPair.sfac (upt C) (dvec (nbasis C) k) = 0 ∨
        ∃ m : Node, b * ‖dvec (nbasis C) k‖ ^ 2 = (m.val : ℝ)) :
    covol (nbasis C) = C.n := by
  classical
  obtain ⟨hfs, hgs, hpp⟩ := D.dens.periodic_poisson (nbasis C) (upt C)
  have hL : ∑ i, ∑ j, ∑' n : Fin 2 → ℤ,
      D.dens.f (b * ‖upt C j - upt C i + lvec (nbasis C) n‖ ^ 2) = (C.n : ℝ) * D.dens.f 0 := by
    have hin : ∀ i j, ∑' n : Fin 2 → ℤ,
        D.dens.f (b * ‖upt C j - upt C i + lvec (nbasis C) n‖ ^ 2) =
          if j = i then D.dens.f 0 else 0 := by
      intro i j
      have hterm : ∀ n : Fin 2 → ℤ,
          D.dens.f (b * ‖upt C j - upt C i + lvec (nbasis C) n‖ ^ 2) =
            if j = i ∧ n = 0 then D.dens.f 0 else 0 := by
        intro n
        change D.dens.f (sval C i j n) = _
        by_cases h : j = i ∧ n = 0
        · rw [if_pos h, (sval_eq_zero_iff C i j n).mpr h]
        · rw [if_neg h]
          obtain ⟨m, hm⟩ := h1 i j n h
          rw [hm, D.dens_f]
      rw [tsum_congr hterm]
      by_cases h : j = i
      · simp only [h, true_and, if_true]
        exact tsum_ite_eq (0 : Fin 2 → ℤ) (fun _ => D.dens.f 0)
      · simp only [h, false_and, if_false, tsum_zero]
    simp_rw [hin]
    simp [Finset.sum_ite_eq']
  have hR : ∑' k : Fin 2 → ℤ, D.dens.g (b * ‖dvec (nbasis C) k‖ ^ 2) *
      Complex.normSq (RadialPair.sfac (upt C) (dvec (nbasis C) k)) =
        D.dens.g 0 * (C.n : ℝ) ^ 2 := by
    rw [tsum_eq_single (0 : Fin 2 → ℤ)]
    · have h0 : dvec (nbasis C) 0 = 0 := (dvec_eq_zero_iff _ _).mpr rfl
      have hs : RadialPair.sfac (upt C) 0 = (C.n : ℂ) := by
        simp [RadialPair.sfac]
      rw [h0, hs, norm_zero, Complex.normSq_natCast]
      congr 1
      · rw [zero_pow two_ne_zero, mul_zero]
      · ring
    · intro k hk
      rcases h2 k hk with h | ⟨m, hm⟩
      · rw [h, map_zero, mul_zero]
      · rw [hm, D.dens_g, zero_mul]
  rw [hL, hR, D.dens_zero] at hpp
  have hn : (C.n : ℝ) ≠ 0 := by exact_mod_cast C.n_pos.ne'
  have hc := (covol_pos (nbasis C)).ne'
  have hg := D.dens_ne
  have h3 : D.dens.g 0 * (C.n : ℝ) * covol (nbasis C) = D.dens.g 0 * (C.n : ℝ) * (C.n : ℝ) := by
    have h4 := congrArg (fun z => covol (nbasis C) * z) hpp
    simp only [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at h4
    linear_combination h4
  exact mul_left_cancel₀ (mul_ne_zero hg hn) h3

/-- Uniqueness from the contacts: no energy enters. -/
lemma optimal_of_contacts (D : AuxData)
    (h1 : ∀ i j n, ¬(j = i ∧ n = 0) → ∃ m : Node, sval C i j n = (m.val : ℝ))
    (h2 : ∀ k : Fin 2 → ℤ, k ≠ 0 →
      RadialPair.sfac (upt C) (dvec (nbasis C) k) = 0 ∨
        ∃ m : Node, b * ‖dvec (nbasis C) k‖ ^ 2 = (m.val : ℝ)) :
    IsOptimalTriangular C.carrier := by
  classical
  have hcov := covol_of_contacts C D h1 h2
  set i0 : Fin C.n := ⟨0, C.n_pos⟩ with hi0
  set gens : Set Plane := {z | ∃ j n, z = upt C j - upt C i0 + lvec (nbasis C) n} with hgens
  set Γ : AddSubgroup Plane := AddSubgroup.closure gens with hΓ
  have hgenΓ : ∀ j n, upt C j - upt C i0 + lvec (nbasis C) n ∈ Γ := fun j n =>
    AddSubgroup.subset_closure ⟨j, n, rfl⟩
  have hBΓ : ∀ n, lvec (nbasis C) n ∈ Γ := by
    intro n
    have := hgenΓ i0 n
    rwa [sub_self, zero_add] at this
  -- integrality
  have hsint : ∀ i j n, ∃ m : ℤ, sval C i j n = m := by
    intro i j n
    by_cases h : j = i ∧ n = 0
    · exact ⟨0, by rw [(sval_eq_zero_iff C i j n).mpr h, Int.cast_zero]⟩
    · obtain ⟨m, hm⟩ := h1 i j n h
      exact ⟨m.val, by rw [hm]; simp⟩
  have hlsub : ∀ n m : Fin 2 → ℤ,
      lvec (nbasis C) (n - m) = lvec (nbasis C) n - lvec (nbasis C) m := by
    intro n m
    unfold lvec
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ => by simp only [Pi.sub_apply, Int.cast_sub, sub_smul])
  have hgg : ∀ x ∈ gens, ∀ y ∈ gens, ∃ m : ℤ, 2 * b * inner ℝ x y = m := by
    rintro x ⟨j, n, rfl⟩ y ⟨k, m, rfl⟩
    obtain ⟨m1, hm1⟩ := hsint i0 j n
    obtain ⟨m2, hm2⟩ := hsint i0 k m
    obtain ⟨m3, hm3⟩ := hsint k j (n - m)
    refine ⟨m1 + m2 - m3, ?_⟩
    have h3 : upt C j - upt C k + lvec (nbasis C) (n - m) =
        (upt C j - upt C i0 + lvec (nbasis C) n) -
          (upt C k - upt C i0 + lvec (nbasis C) m) := by
      rw [hlsub]; abel
    unfold sval at hm1 hm2 hm3
    rw [h3, norm_sub_sq_real] at hm3
    push_cast
    linear_combination hm1 + hm2 - hm3
  have hΓg : ∀ x ∈ Γ, ∀ y ∈ gens, ∃ m : ℤ, 2 * b * inner ℝ x y = m := by
    intro x hx y hy
    induction hx using AddSubgroup.closure_induction with
    | mem z hz => exact hgg z hz y hy
    | zero => exact ⟨0, by simp⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨m, hm⟩ := hz
      obtain ⟨m', hm'⟩ := hz'
      exact ⟨m + m', by rw [inner_add_left, mul_add, hm, hm', Int.cast_add]⟩
    | neg z _ hz =>
      obtain ⟨m, hm⟩ := hz
      exact ⟨-m, by rw [inner_neg_left, mul_neg, hm, Int.cast_neg]⟩
  have hΓΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ m : ℤ, 2 * b * inner ℝ x y = m := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz => exact hΓg x hx z hz
    | zero => exact ⟨0, by simp⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨m, hm⟩ := hz
      obtain ⟨m', hm'⟩ := hz'
      exact ⟨m + m', by rw [inner_add_right, mul_add, hm, hm', Int.cast_add]⟩
    | neg z _ hz =>
      obtain ⟨m, hm⟩ := hz
      exact ⟨-m, by rw [inner_neg_right, mul_neg, hm, Int.cast_neg]⟩
  have hint : ∀ γ ∈ Γ, ∃ m : ℤ, b * ‖γ‖ ^ 2 = m := by
    intro γ hγ
    induction hγ using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨j, n, rfl⟩ := hz
      exact hsint i0 j n
    | zero => exact ⟨0, by simp⟩
    | add z z' hz1 hz2 hz hz' =>
      obtain ⟨m, hm⟩ := hz
      obtain ⟨m', hm'⟩ := hz'
      obtain ⟨m'', hm''⟩ := hΓΓ z hz1 z' hz2
      refine ⟨m + m'' + m', ?_⟩
      rw [norm_add_sq_real]
      push_cast
      linear_combination hm + hm' + hm''
    | neg z _ hz =>
      obtain ⟨m, hm⟩ := hz
      exact ⟨m, by rw [norm_neg, hm]⟩
  -- apply the reduced-basis lemma
  have hinc : ∀ j k n, (upt C j - upt C i0) - (upt C k - upt C i0) = lvec (nbasis C) n →
      j = k := by
    intro j k n h
    have h3 : upt C j - upt C k + lvec (nbasis C) (-n) = 0 := by
      have : lvec (nbasis C) (-n) = -lvec (nbasis C) n := by
        have := hlsub 0 n
        rw [zero_sub] at this
        rw [this]
        simp [lvec]
      rw [this, ← h]; abel
    exact ((diff_eq_zero_iff C k j (-n)).mp h3).1
  obtain ⟨u, w, hu, hw, huw, hspan, hcover⟩ := triangular_of_integral Γ (nbasis C) C.n_pos hBΓ
    hint (fun j => upt C j - upt C i0)
    (fun j => by
      have := hgenΓ j 0
      have h0 : lvec (nbasis C) 0 = 0 := by simp [lvec]
      rwa [h0, add_zero] at this)
    hinc hcov
  -- the isometry
  have hb := b_pos
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hsqm : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  set f1 : Plane := Real.sqrt b • u with hf1
  set f2 : Plane := (Real.sqrt b)⁻¹ • (w - (1 / 2 : ℝ) • u) with hf2
  have huu : inner ℝ u u = 1 / b := by
    rw [real_inner_self_eq_norm_sq, eq_div_iff hb.ne', mul_comm]; exact hu
  have hww : inner ℝ w w = 1 / b := by
    rw [real_inner_self_eq_norm_sq, eq_div_iff hb.ne', mul_comm]; exact hw
  have huw' : inner ℝ u w = 1 / (2 * b) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hb.ne')]
    linear_combination 2 * huw
  have hon : Orthonormal ℝ ![f1, f2] := by
    have h11 : inner ℝ f1 f1 = (1 : ℝ) := by
      rw [hf1, real_inner_smul_left, real_inner_smul_right, huu, ← mul_assoc, hsqm]
      field_simp
    have h12 : inner ℝ f1 f2 = (0 : ℝ) := by
      rw [hf1, hf2, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
        real_inner_smul_right, huu, huw']
      have : 1 / (2 * b) - 1 / 2 * (1 / b) = 0 := by field_simp; ring
      rw [this, mul_zero, mul_zero]
    have h22 : inner ℝ f2 f2 = (1 : ℝ) := by
      rw [hf2, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, hsqm]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm u w, huu, hww, huw']
      have hbs : b ^ 2 = 3 / 4 := b_sq
      field_simp
      linear_combination (-4 : ℝ) * hbs
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using h11
    · simpa using h12
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero,
        one_ne_zero, if_false]
      rw [real_inner_comm]; exact h12
    · simpa using h22
  have hspanf : ⊤ ≤ Submodule.span ℝ (Set.range ![f1, f2]) := by
    refine le_of_eq (Eq.symm ?_)
    exact hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  set ob : OrthonormalBasis (Fin 2) ℝ Plane := OrthonormalBasis.mk hon hspanf with hob
  set Φ : Plane ≃ₗᵢ[ℝ] Plane := ob.repr.symm with hΦ
  have hΦap : ∀ z : Plane, Φ z = z 0 • f1 + z 1 • f2 := by
    intro z
    rw [hΦ, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two, hob, OrthonormalBasis.coe_mk]
    simp
  have hΦtri : ∀ p : ℤ × ℤ, Φ (triPoint aLJ p) = lam • ((p.1 : ℝ) • u + (p.2 : ℝ) • w) := by
    intro p
    rw [hΦap]
    have h0 : (triPoint aLJ p) 0 = aLJ * ((p.1 : ℝ) + p.2 / 2) := by simp [triPoint]
    have h1' : (triPoint aLJ p) 1 = aLJ * (b * p.2) := by
      simp [triPoint, OAI.SharpPlanar.b]
    rw [h0, h1', hf1, hf2]
    have hbdiv : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    have e1 : (aLJ * (b * (p.2 : ℝ))) • (Real.sqrt b)⁻¹ • (w - (1 / 2 : ℝ) • u) =
        (lam * p.2) • (w - (1 / 2 : ℝ) • u) := by
      rw [smul_smul]
      congr 1
      unfold lam
      linear_combination (aLJ * (p.2 : ℝ)) * hbdiv
    rw [e1, smul_smul, show aLJ * ((p.1 : ℝ) + p.2 / 2) * Real.sqrt b =
      lam * ((p.1 : ℝ) + p.2 / 2) by unfold lam; ring]
    module
  set φ : Plane ≃ᵢ Plane := Φ.toIsometryEquiv.trans (IsometryEquiv.addRight (C.pts i0)) with hφ
  have hφap : ∀ p : ℤ × ℤ, φ (triPoint aLJ p) =
      lam • ((p.1 : ℝ) • u + (p.2 : ℝ) • w) + C.pts i0 := by
    intro p
    rw [← hΦtri]
    rfl
  -- the carrier
  have hlam := lam_pos.ne'
  have hpt : ∀ j n, C.pts j + lvec C.basis n =
      lam • (upt C j - upt C i0 + lvec (nbasis C) n) + C.pts i0 := by
    intro j n
    rw [lvec_nbasis]
    unfold upt
    rw [smul_add, smul_sub, smul_inv_smul₀ hlam, smul_inv_smul₀ hlam, smul_inv_smul₀ hlam]
    abel
  refine ⟨φ, Set.ext (fun x => ⟨?_, ?_⟩)⟩
  · rintro ⟨j, hj⟩
    obtain ⟨n, hn⟩ := (mem_lattice_iff C _).mp hj
    have hx : x = C.pts j + lvec C.basis n := by rw [hn]; abel
    obtain ⟨p, q, hpq⟩ := (hspan _).mp (hgenΓ j n)
    refine ⟨triPoint aLJ (p, q), ⟨_, rfl⟩, ?_⟩
    rw [hφap, hx, hpt, hpq]
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    have hmem : (p.1 : ℝ) • u + (p.2 : ℝ) • w ∈ Γ := (hspan _).mpr ⟨p.1, p.2, rfl⟩
    obtain ⟨j, n, hjn⟩ := hcover _ hmem
    refine ⟨j, (mem_lattice_iff C _).mpr ⟨n, ?_⟩⟩
    rw [hφap, hjn, ← hpt]
    abel

/-- Uniqueness: a minimiser is the triangular lattice. -/
lemma optimal_of_energy (D : AuxData) (heq : C.energy = eTri) :
    IsOptimalTriangular C.carrier :=
  optimal_of_contacts C D ((lower_and_contacts C D).2 heq).1 ((lower_and_contacts C D).2 heq).2

end Config

theorem periodicUniqueness_of_aux (D : AuxData) : PeriodicUniqueness := fun C =>
  ⟨(lower_and_contacts C D).1, optimal_of_energy C D, energy_of_optimal C⟩

end LJ
