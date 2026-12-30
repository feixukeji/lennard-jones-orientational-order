import LJLocal.Hex
import LJ.Periodic
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Exact rigidity and the compactness gap lemma
-/

open Filter Topology

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

lemma V_neg {r : ℝ} (hr : aLJ ≤ r) : V r < 0 := by
  have ha := aLJ_pos
  have hr0 : 0 < r := lt_of_lt_of_le ha hr
  have h6 : 1 / 2 < r ^ 6 := half_lt_aLJ_pow_six.trans_le (pow_le_pow_left₀ ha.le hr 6)
  have e : V r = (r ^ 6)⁻¹ * ((r ^ 6)⁻¹ - 2) := by
    unfold V
    rw [show r ^ 12 = (r ^ 6) ^ 2 by ring]
    have : r ^ 6 ≠ 0 := by positivity
    field_simp
  rw [e]
  refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ?_)
  rw [inv_lt_comm₀ (by positivity) two_pos]
  linarith

/-- Basis of the plane from two linearly independent vectors. -/
noncomputable def basis2 {u v : Plane} (h : LinearIndependent ℝ ![u, v]) :
    Module.Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank h (by simp)

lemma mem_span_basis2 {u v : Plane} (h : LinearIndependent ℝ ![u, v]) (z : Plane) :
    z ∈ Submodule.span ℤ (Set.range (basis2 h)) ↔ ∃ m n : ℤ, z = m • u + n • v := by
  have hr : Set.range (basis2 h) = {u, v} := by
    rw [basis2, coe_basisOfLinearIndependentOfCardEqFinrank]
    simp [Set.pair_comm]
  rw [hr, Submodule.mem_span_pair]
  constructor <;> rintro ⟨m, n, e⟩ <;> exact ⟨m, n, e.symm⟩

/-- A set with all squared distances in `a² ℕ` lies in a lattice with minimal distance `≥ a`. -/
lemma exists_lattice (S : Set Plane) (h0 : (0 : Plane) ∈ S)
    (hint : ∀ p ∈ S, ∀ q ∈ S, ∃ m : ℤ, ‖p - q‖ ^ 2 = aLJ ^ 2 * m) :
    ∃ B : Module.Basis (Fin 2) ℝ Plane, S ⊆ Submodule.span ℤ (Set.range B) ∧
      ∀ v ∈ Submodule.span ℤ (Set.range B), v ≠ 0 → aLJ ≤ ‖v‖ := by
  have ha := aLJ_pos
  set Γ : AddSubgroup Plane := AddSubgroup.closure S with hΓ
  have hnormS : ∀ p ∈ S, ∃ m : ℤ, ‖p‖ ^ 2 = aLJ ^ 2 * m := fun p hp => by
    simpa using hint p hp 0 h0
  have hin : ∀ p ∈ S, ∀ q ∈ S, ∃ m : ℤ, 2 * inner ℝ p q = aLJ ^ 2 * m := by
    intro p hp q hq
    obtain ⟨m1, e1⟩ := hnormS p hp
    obtain ⟨m2, e2⟩ := hnormS q hq
    obtain ⟨m3, e3⟩ := hint p hp q hq
    refine ⟨m1 + m2 - m3, ?_⟩
    rw [norm_sub_sq_real] at e3
    push_cast
    linear_combination e1 + e2 - e3
  have hin1 : ∀ γ ∈ Γ, ∀ q ∈ S, ∃ m : ℤ, 2 * inner ℝ γ q = aLJ ^ 2 * m := by
    intro γ hγ q hq
    induction hγ using AddSubgroup.closure_induction with
    | mem x hx => exact hin x hx q hq
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, e⟩ := hx
      obtain ⟨n, f⟩ := hy
      exact ⟨m + n, by rw [inner_add_left]; push_cast; linear_combination e + f⟩
    | neg x _ hx =>
      obtain ⟨m, e⟩ := hx
      exact ⟨-m, by rw [inner_neg_left]; push_cast; linear_combination -e⟩
  have hin2 : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, ∃ m : ℤ, 2 * inner ℝ γ γ' = aLJ ^ 2 * m := by
    intro γ hγ γ' hγ'
    induction hγ' using AddSubgroup.closure_induction with
    | mem x hx => exact hin1 γ hγ x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, e⟩ := hx
      obtain ⟨n, f⟩ := hy
      exact ⟨m + n, by rw [inner_add_right]; push_cast; linear_combination e + f⟩
    | neg x _ hx =>
      obtain ⟨m, e⟩ := hx
      exact ⟨-m, by rw [inner_neg_right]; push_cast; linear_combination -e⟩
  have hnorm : ∀ γ ∈ Γ, ∃ m : ℤ, ‖γ‖ ^ 2 = aLJ ^ 2 * m := by
    intro γ hγ
    induction hγ using AddSubgroup.closure_induction with
    | mem x hx => exact hnormS x hx
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy ex ey =>
      obtain ⟨m, e⟩ := ex
      obtain ⟨n, f⟩ := ey
      obtain ⟨k, g⟩ := hin2 x hx y hy
      exact ⟨m + k + n, by rw [norm_add_sq_real]; push_cast; linear_combination e + f + g⟩
    | neg x _ ex =>
      obtain ⟨m, e⟩ := ex
      exact ⟨m, by rw [norm_neg]; exact e⟩
  have hmin : ∀ γ ∈ Γ, γ ≠ 0 → aLJ ≤ ‖γ‖ := by
    intro γ hγ hne
    obtain ⟨m, e⟩ := hnorm γ hγ
    have h1 : 0 < ‖γ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    rw [e] at h1
    have h2 : (0 : ℝ) < m := pos_of_mul_pos_right h1 (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast h2)
    refine (pow_le_pow_iff_left₀ ha.le (norm_nonneg _) two_ne_zero).mp ?_
    rw [e]
    exact le_mul_of_one_le_right (sq_nonneg _) h3
  have hSΓ : S ⊆ Γ := AddSubgroup.subset_closure
  by_cases hind : ∃ u ∈ S, ∃ v ∈ S, LinearIndependent ℝ ![u, v]
  · obtain ⟨u, hu, v, hv, huv⟩ := hind
    set L : Submodule ℤ Plane := Γ.toIntSubmodule with hL
    have hmemL : ∀ γ, γ ∈ L ↔ γ ∈ Γ := fun γ => Iff.rfl
    have hdisc : DiscreteTopology L := by
      refine discreteTopology_of_isOpen_singleton_zero ?_
      rw [Metric.isOpen_singleton_iff]
      refine ⟨aLJ, ha, fun γ hγ => ?_⟩
      by_contra hne
      have h1 : (γ : Plane) ≠ 0 := fun h => hne (Subtype.ext h)
      have h2 := hmin γ γ.2 h1
      rw [Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right] at hγ
      linarith
    have hzl : IsZLattice ℝ L := by
      refine ⟨?_⟩
      have h1 : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
        huv.span_eq_top_of_card_eq_finrank' (by simp)
      rw [eq_top_iff, ← h1]
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hSΓ hu
      · exact hSΓ hv
    have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
    have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
    have hrank : Module.finrank ℤ L = 2 := by
      rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
    set b := Module.finBasisOfFinrankEq ℤ L hrank with hb
    refine ⟨b.ofZLatticeBasis ℝ L, ?_, ?_⟩
    · rw [b.ofZLatticeBasis_span ℝ]
      exact hSΓ
    · rw [b.ofZLatticeBasis_span ℝ]
      exact fun z hz hne => hmin z hz hne
  by_cases hz : ∀ p ∈ S, p = 0
  · have hp1 : ((1, 0) : ℤ × ℤ) ∈ firstShell := by decide
    have hli : LinearIndependent ℝ ![ev (1, 0), ev (0, 1)] := by
      rw [LinearIndependent.pair_iff]
      intro s t e
      have h1 := norm_sq_adj (u := (1, 0)) (w := (0, 1)) hp1 (by decide) (by decide) s t
      rw [e, norm_zero] at h1
      have h2 : s ^ 2 + s * t + t ^ 2 = 0 := by
        have := mul_eq_zero.mp (show aLJ ^ 2 * (s ^ 2 + s * t + t ^ 2) = 0 by rw [← h1]; ring)
        exact this.resolve_left (pow_ne_zero _ ha.ne')
      constructor
      · nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t]
      · nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t]
    refine ⟨basis2 hli, ?_, ?_⟩
    · intro p hp
      rw [hz p hp]; exact zero_mem _
    · intro z hzm hne
      obtain ⟨m, n, e⟩ := (mem_span_basis2 hli z).mp hzm
      have : z = ev (m • (1, 0) + n • (0, 1)) := by
        rw [ev_lin, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      rw [this]
      refine aLJ_le_norm_ev (fun h => hne ?_)
      rw [this, h]
      ext i; fin_cases i <;> simp [ev, triPoint]
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ S, u ≠ 0 := by
    by_contra h
    exact hz fun p hp => by
      by_contra hp0
      exact h ⟨p, hp, hp0⟩
  have hline : ∀ p ∈ S, ∃ t : ℝ, p = t • u := by
    intro p hp
    have h1 : ¬ LinearIndependent ℝ ![u, p] := fun h => hind ⟨u, hu, p, hp, h⟩
    rw [LinearIndependent.pair_iff' hu0] at h1
    push Not at h1
    obtain ⟨t, ht⟩ := h1
    exact ⟨t, ht.symm⟩
  have hΓline : ∀ γ ∈ Γ, ∃ t : ℝ, γ = t • u := by
    intro γ hγ
    induction hγ using AddSubgroup.closure_induction with
    | mem x hx => exact hline x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, (add_smul _ _ _).symm⟩
    | neg x _ hx =>
      obtain ⟨s, rfl⟩ := hx
      exact ⟨-s, (neg_smul _ _).symm⟩
  let f : ℝ →+ Plane := (smulAddHom ℝ Plane).flip u
  set T : AddSubgroup ℝ := Γ.comap f with hT
  have hmemT : ∀ t, t ∈ T ↔ t • u ∈ Γ := fun t => Iff.rfl
  obtain ⟨g0, hg0⟩ : ∃ g0, T = AddSubgroup.closure {g0} := by
    refine (AddSubgroup.dense_or_cyclic T).resolve_left (fun hd => ?_)
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    obtain ⟨t, htT, ht⟩ := hd.exists_between (show (0 : ℝ) < aLJ / ‖u‖ by positivity)
    have h1 := hmin _ ((hmemT t).mp htT) (smul_ne_zero ht.1.ne' hu0)
    rw [norm_smul, Real.norm_of_nonneg ht.1.le] at h1
    have h2 := (lt_div_iff₀ hun).mp ht.2
    linarith
  set g : Plane := g0 • u with hg
  have hΓg : ∀ γ ∈ Γ, ∃ n : ℤ, γ = n • g := by
    intro γ hγ
    obtain ⟨t, rfl⟩ := hΓline γ hγ
    have : t ∈ T := (hmemT t).mpr hγ
    rw [hg0, AddSubgroup.mem_closure_singleton] at this
    obtain ⟨n, hn⟩ := this
    refine ⟨n, ?_⟩
    rw [← hn, hg, zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul]
  have hgΓ : g ∈ Γ := (hmemT g0).mp (hg0 ▸ AddSubgroup.subset_closure rfl)
  have hg0' : g ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := hΓg u (hSΓ hu)
    rw [h, smul_zero] at hn
    exact hu0 hn
  set Jg : Plane := !₂[-(g 1), g 0] with hJg
  have hJ0 : Jg 0 = -(g 1) := by simp [hJg]
  have hJ1 : Jg 1 = g 0 := by simp [hJg]
  have hnorm2 : ∀ s t : ℝ, ‖s • g + t • Jg‖ ^ 2 = (s ^ 2 + t ^ 2) * ‖g‖ ^ 2 := by
    intro s t
    rw [norm_sq_coord, norm_sq_coord]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hJ0, hJ1]
    ring
  have hgn : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg0') 2
  have hli : LinearIndependent ℝ ![g, Jg] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have h1 := hnorm2 s t
    rw [e, norm_zero] at h1
    have h2 : s ^ 2 + t ^ 2 = 0 := by
      have := mul_eq_zero.mp (show (s ^ 2 + t ^ 2) * ‖g‖ ^ 2 = 0 by rw [← h1]; ring)
      exact this.resolve_right hgn.ne'
    constructor
    · nlinarith [sq_nonneg s, sq_nonneg t]
    · nlinarith [sq_nonneg s, sq_nonneg t]
  refine ⟨basis2 hli, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn⟩ := hΓg p (hSΓ hp)
    exact (mem_span_basis2 hli p).mpr ⟨n, 0, by rw [zero_smul, add_zero]; exact hn⟩
  · intro z hzm hne
    obtain ⟨m, n, e⟩ := (mem_span_basis2 hli z).mp hzm
    have e' : z = (m : ℝ) • g + (n : ℝ) • Jg := by
      rw [e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    have hmn : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      have : m ≠ 0 ∨ n ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (by rw [e, h.1, h.2, zero_smul, zero_smul, add_zero])
      have : 0 < m ^ 2 + n ^ 2 := by
        rcases this with h | h
        · have := sq_pos_of_ne_zero h; positivity
        · have := sq_pos_of_ne_zero h; positivity
      exact_mod_cast this
    have h1 := hmin g hgΓ hg0'
    refine h1.trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_)
    rw [e', hnorm2]
    exact le_mul_of_one_le_left hgn.le hmn

/-- Exact rigidity. -/
lemma rigidity (D : AuxData) {K : Type*} (μ : K → Plane) (hinj : Function.Injective μ) (k0 : K)
    (h0 : μ k0 = 0)
    (hint : ∀ k k', ∃ m : ℤ, ‖μ k - μ k'‖ ^ 2 = aLJ ^ 2 * m)
    (hsum : Summable (fun k => V ‖μ k‖)) (hle : ∑' k, V ‖μ k‖ ≤ 2 * eTri) :
    ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, Set.range μ = Set.range (fun p => Q (ev p)) := by
  classical
  obtain ⟨B, hSB, hmin⟩ := exists_lattice (Set.range μ) ⟨k0, h0⟩ (by
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩; exact hint k k')
  let C : PeriodicConfig := ⟨B, 1, one_pos, fun _ => 0, fun i j _ => Subsingleton.elim i j⟩
  have hcar : ∀ x, x ∈ C.carrier ↔ x ∈ Submodule.span ℤ (Set.range B) := by
    intro x
    constructor
    · rintro ⟨i, h⟩
      simpa [C, PeriodicConfig.lattice] using h
    · intro h
      exact ⟨⟨0, one_pos⟩, by simpa [C, PeriodicConfig.lattice] using h⟩
  set i0 : Fin C.n := ⟨0, C.n_pos⟩ with hi0
  set Y := {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i0} with hY
  set F : Y → ℝ := fun X => V (dist (C.pts i0) X.1) with hF
  have hFsum : Summable F := (pointsum C i0).1
  have hFval : ∀ X : Y, F X = V ‖X.1‖ := fun X => by
    change V (dist (0 : Plane) X.1) = _
    rw [dist_zero_left]
  have hFneg : ∀ X : Y, F X < 0 := by
    intro X
    rw [hFval]
    exact V_neg (hmin _ ((hcar _).mp X.2.1) X.2.2)
  have henergy : C.energy = (1 / 2) * ∑' X, F X := by
    have : C.energy = (2 * ((1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin 1,
        ∑' X : {X : Plane // X ∈ C.carrier ∧ X ≠ C.pts i}, V (dist (C.pts i) X.1) := rfl
    rw [this, Fin.sum_univ_one, Nat.cast_one]
    change (2 * (1 : ℝ))⁻¹ * ∑' X, F X = _
    norm_num
  have hC := periodicUniqueness_of_aux D C
  -- embed the nonzero points of `μ`
  have hmem : ∀ k : {k : K // k ≠ k0}, μ k.1 ∈ C.carrier ∧ μ k.1 ≠ C.pts i0 := by
    intro k
    refine ⟨(hcar _).mpr (hSB ⟨_, rfl⟩), ?_⟩
    change μ k.1 ≠ 0
    rw [← h0]
    exact fun e => k.2 (hinj e)
  let e : {k : K // k ≠ k0} → Y := fun k => ⟨μ k.1, hmem k⟩
  have einj : Function.Injective e := fun k k' h =>
    Subtype.ext (hinj (congrArg Subtype.val h))
  have hV0 : V ‖μ k0‖ = 0 := by rw [h0, norm_zero]; simp [V]
  have hsub : ∑' k : {k : K // k ≠ k0}, V ‖μ k.1‖ = ∑' k, V ‖μ k‖ := by
    refine tsum_subtype_eq_of_support_subset (s := {k | k ≠ k0}) (f := fun k => V ‖μ k‖) ?_
    intro k hk e'
    exact hk (by change V ‖μ k‖ = 0; rw [e']; exact hV0)
  have hsum' : Summable (fun k : {k : K // k ≠ k0} => -V ‖μ k.1‖) :=
    (hsum.comp_injective Subtype.val_injective).neg
  have hFe : ∀ k : {k : K // k ≠ k0}, -F (e k) = -V ‖μ k.1‖ := fun k => by rw [hFval]
  have h1 : ∑' k : {k : K // k ≠ k0}, -V ‖μ k.1‖ ≤ ∑' X, -F X :=
    hsum'.tsum_le_tsum_of_inj e einj (fun X _ => (neg_pos.mpr (hFneg X)).le)
      (fun k => (hFe k).ge) hFsum.neg
  rw [tsum_neg, tsum_neg, hsub] at h1
  have h2 : eTri ≤ (1 / 2) * ∑' X, F X := henergy ▸ hC.1
  have h3 : C.energy = eTri := by rw [henergy]; linarith
  have hsurj : ∀ X : Y, ∃ k, e k = X := by
    intro X0
    by_contra hX0
    have h4 : ∑' k : {k : K // k ≠ k0}, -V ‖μ k.1‖ ≤ ∑' X, (if X = X0 then 0 else -F X) := by
      refine hsum'.tsum_le_tsum_of_inj e einj (fun X _ => ?_) (fun k => ?_) ?_
      · split
        · exact le_rfl
        · exact (neg_pos.mpr (hFneg X)).le
      · rw [if_neg (fun h => hX0 ⟨k, h⟩)]; exact (hFe k).ge
      · refine Summable.of_nonneg_of_le (fun X => ?_) (fun X => ?_) hFsum.neg
        · split
          · exact le_rfl
          · exact (neg_pos.mpr (hFneg X)).le
        · split
          · exact (neg_pos.mpr (hFneg X)).le
          · exact le_rfl
    have h5 : ∑' X, (if X = X0 then 0 else -F X) < ∑' X, -F X := by
      refine Summable.tsum_lt_tsum (i := X0) (fun X => ?_) ?_ ?_ hFsum.neg
      · split
        · exact (neg_pos.mpr (hFneg X)).le
        · exact le_rfl
      · rw [if_pos rfl]; exact neg_pos.mpr (hFneg X0)
      · refine Summable.of_nonneg_of_le (fun X => ?_) (fun X => ?_) hFsum.neg
        · split
          · exact le_rfl
          · exact (neg_pos.mpr (hFneg X)).le
        · split
          · exact (neg_pos.mpr (hFneg X)).le
          · exact le_rfl
    have h6 := h4.trans_lt h5
    rw [tsum_neg, tsum_neg, hsub] at h6
    linarith
  have hrange : Set.range μ = C.carrier := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact (hcar _).mpr (hSB ⟨_, rfl⟩)
    · intro hz
      by_cases hz0 : z = 0
      · exact ⟨k0, by rw [h0, hz0]⟩
      · obtain ⟨k, hk⟩ := hsurj ⟨z, hz, hz0⟩
        exact ⟨k.1, congrArg Subtype.val hk⟩
  obtain ⟨φ, hφ⟩ := hC.2.mp h3
  set L := φ.toRealLinearIsometryEquiv with hL
  have hφL : ∀ z, φ z = L z + φ 0 := by
    intro z
    rw [hL, IsometryEquiv.toRealLinearIsometryEquiv_apply]
    abel
  have h0c : (0 : Plane) ∈ C.carrier := hrange ▸ ⟨k0, h0⟩
  rw [hφ] at h0c
  obtain ⟨_, ⟨p0, rfl⟩, hp0⟩ := h0c
  have hshift : ∀ p, φ (ev p) = L (ev (p - p0)) := by
    intro p
    have h1 := hφL (ev p0)
    change φ (ev p0) = 0 at hp0
    rw [hp0] at h1
    rw [hφL, ev_sub, map_sub]
    have : φ 0 = -L (ev p0) := eq_neg_of_add_eq_zero_right h1.symm
    rw [this, sub_eq_add_neg]
  refine ⟨L, ?_⟩
  rw [hrange, hφ, ← Set.range_comp]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p - p0, (hshift p).symm⟩
  · rintro ⟨p, rfl⟩
    refine ⟨p + p0, ?_⟩
    change φ (ev (p + p0)) = _
    rw [hshift, add_sub_cancel_right]

end LJ.Local
