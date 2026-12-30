import LJLocal.Soft
import LJLocal.Rigidity
import LJ.LocalConst

/-! # Exact rigidity for bounded potentials -/

open Filter Topology

namespace LJ.Local

open LJ
open OAI.SharpPlanar (b b_pos hexNat firstShell firstShell_iff Node)

namespace Soft

/-- A set through the origin with integral squared distances whose energy at the origin is not
above that of the lattice is a rotated copy of the lattice. -/
lemma rigidity (D : Soft) {K : Type*} (μ : K → Plane) (hinj : Function.Injective μ) (k0 : K)
    (h0 : μ k0 = 0)
    (hint : ∀ k k', ∃ m : ℤ, ‖μ k - μ k'‖ ^ 2 = aLJ ^ 2 * m)
    (hsum : Summable (fun k => uz D (μ k))) (hle : ∑' k, uz D (μ k) ≤ 2 * eS D) :
    ∃ Q : Plane ≃ₗᵢ[ℝ] Plane, Set.range μ = Set.range (fun p => Q (ev p)) := by
  classical
  obtain ⟨D0⟩ := exists_localData
  have ha := aLJ_pos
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
  have hmemB : ∀ x, x ∈ Submodule.span ℤ (Set.range B) ↔ ∃ n : Fin 2 → ℤ, lvec B n = x :=
    fun x => mem_lattice_iff C x
  set i0 : Fin C.n := ⟨0, C.n_pos⟩ with hi0
  have hsub : ∀ i : Fin C.n, i = i0 := fun i => Subsingleton.elim (α := Fin 1) i i0
  -- squared distances
  have hs : ∀ i j n, sval C i j n = ‖lvec B n‖ ^ 2 / aLJ ^ 2 := by
    intro i j n
    have e : upt C j - upt C i + lvec (nbasis C) n = lam⁻¹ • lvec B n := by
      rw [hsub i, hsub j, sub_self, zero_add, lvec_nbasis]
    unfold sval
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, lam_sq]
    have := b_pos.ne'
    field_simp
  obtain ⟨hfs, hgs, hpp⟩ := D.P.periodic_poisson (nbasis C) (upt C)
  set s : (Fin 2 → ℤ) → ℝ := fun n => ‖lvec B n‖ ^ 2 / aLJ ^ 2 with hsd
  have hfs' : Summable fun n => D.P.f (s n) := (hfs i0 i0).congr fun n => by
    change D.P.f (sval C i0 i0 n) = _; rw [hs]
  set g : (Fin 2 → ℤ) → ℝ := fun k => D.P.g (b * ‖dvec (nbasis C) k‖ ^ 2) *
    Complex.normSq (RadialPair.sfac (upt C) (dvec (nbasis C) k)) with hg
  have hF : ∑' n, D.P.f (s n) = (covol (nbasis C))⁻¹ * ∑' k, g k := by
    rw [hg, ← hpp]
    change _ = ∑ i : Fin 1, ∑ j : Fin 1, ∑' n, D.P.f (sval C i j n)
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    exact tsum_congr fun n => by rw [hs]
  have hgnn : ∀ k, 0 ≤ g k := fun k =>
    mul_nonneg (D.g_nonneg _ (mul_nonneg b_pos.le (sq_nonneg _))) (Complex.normSq_nonneg _)
  have hcov : 0 < (covol (nbasis C))⁻¹ := inv_pos.mpr (covol_pos _)
  have hg0 : 0 ≤ ∑' k, g k := tsum_nonneg hgnn
  have hs0 : s 0 = 0 := by
    rw [hsd]; simp only [(lvec_eq_zero_iff B 0).mpr rfl]; simp
  have hsne : ∀ n, n ≠ 0 → 1 ≤ s n := by
    intro n hn
    have h1 := hmin _ ((hmemB _).mpr ⟨n, rfl⟩) (mt (lvec_eq_zero_iff B n).mp hn)
    rw [hsd]; dsimp only
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ ha.le h1 2
  have hsnn : ∀ n, 0 ≤ s n := fun n => by rw [hsd]; positivity
  -- the part of `f` away from the origin
  set F : (Fin 2 → ℤ) → ℝ := fun n => if n = 0 then 0 else D.P.f (s n) with hFd
  have hF0 : HasSum F ((covol (nbasis C))⁻¹ * ∑' k, g k - D.P.f 0) := by
    have h1 := (hF ▸ hfs'.hasSum).sub (hasSum_ite_eq (0 : Fin 2 → ℤ) (D.P.f 0))
    refine h1.congr_fun fun n => ?_
    rw [hFd]; dsimp only
    split
    · rename_i h; rw [h, hs0, sub_self]
    · rw [sub_zero]
  -- the energy
  set T : (Fin 2 → ℤ) → ℝ := fun n => uz D (lvec B n) with hTd
  have hT0 : T 0 = 0 := by
    rw [hTd]; simp only [(lvec_eq_zero_iff B 0).mpr rfl]; exact uz_zero D
  have hTU : ∀ n, n ≠ 0 → T n = D.U (s n) := fun n hn =>
    uz_ne D (mt (lvec_eq_zero_iff B n).mp hn)
  have hTneg : ∀ n, n ≠ 0 → T n < 0 := fun n hn => by rw [hTU n hn]; exact D.neg _ (hsne n hn)
  have hTnp : ∀ n, T n ≤ 0 := fun n => by
    by_cases hn : n = 0
    · rw [hn, hT0]
    · exact (hTneg n hn).le
  have hFT : ∀ n, F n ≤ T n := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hT0, hFd]; simp
    · rw [hTU n hn, hFd]; simp only [if_neg hn]; exact D.le _ (hsnn n)
  have hTs : Summable T := by
    refine Summable.of_norm_bounded hF0.summable.norm fun n => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (hTnp n),
      abs_of_nonpos ((hFT n).trans (hTnp n))]
    linarith [hFT n]
  -- the embedding
  have hidx : ∀ k, ∃ n, lvec B n = μ k := fun k => (hmemB _).mp (hSB ⟨k, rfl⟩)
  choose ι hι using hidx
  have ιinj : Function.Injective ι := fun k k' h => hinj (by rw [← hι, h, hι])
  have hι0 : ι k0 = 0 := (lvec_eq_zero_iff B _).mp ((hι k0).trans h0)
  have hTι : ∀ k, T (ι k) = uz D (μ k) := fun k => by rw [hTd]; simp only [hι]
  have hTle : ∑' n, T n ≤ ∑' k, uz D (μ k) := by
    have h1 : ∑' k, -uz D (μ k) ≤ ∑' n, -T n :=
      hsum.neg.tsum_le_tsum_of_inj ι ιinj (fun n _ => neg_nonneg.mpr (hTnp n))
        (fun k => by rw [hTι]) hTs.neg
    rw [tsum_neg, tsum_neg] at h1
    linarith
  have hFTs : ∑' n, F n ≤ ∑' n, T n := hF0.summable.tsum_le_tsum hFT hTs
  rw [hF0.tsum_eq] at hFTs
  have he : 2 * eS D = -D.P.f 0 := by unfold eS; ring
  have hcg : 0 ≤ (covol (nbasis C))⁻¹ * ∑' k, g k := mul_nonneg hcov.le hg0
  have hg00 : ∑' k, g k = 0 := by
    have h1 : (covol (nbasis C))⁻¹ * ∑' k, g k = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hcov.ne'
  rw [hg00, mul_zero] at hFTs
  have hTeq : ∑' n, T n = ∑' n, F n := by
    rw [hF0.tsum_eq, hg00, mul_zero]; linarith
  have hsurj : ∀ n, ∃ k, ι k = n := by
    intro n
    by_contra hn
    have hn0 : n ≠ 0 := fun h => hn ⟨k0, by rw [hι0, h]⟩
    have h1 : ∑' k, -uz D (μ k) ≤ ∑' m, (-T m - if m = n then -T n else 0) := by
      refine hsum.neg.tsum_le_tsum_of_inj ι ιinj (fun m _ => ?_) (fun k => ?_)
        (hTs.neg.sub (hasSum_ite_eq n (-T n)).summable)
      · split
        · rename_i h; rw [h, sub_self]
        · rw [sub_zero]; exact neg_nonneg.mpr (hTnp m)
      · rw [if_neg (fun h => hn ⟨k, h⟩), sub_zero, hTι]
    rw [hTs.neg.tsum_sub (hasSum_ite_eq n (-T n)).summable, tsum_ite_eq, tsum_neg, tsum_neg] at h1
    linarith [hTneg n hn0]
  have hzero : ∀ n, T n = F n := by
    intro n
    have hs1 := (hTs.sub hF0.summable).hasSum
    rw [hTs.tsum_sub hF0.summable, hTeq, sub_self] at hs1
    have h1 := (hasSum_zero_iff_of_nonneg (fun n => sub_nonneg.mpr (hFT n))).mp hs1
    exact sub_eq_zero.mp (congrFun h1 n)
  have h1 : ∀ i j n, ¬(j = i ∧ n = 0) → ∃ m : Node, sval C i j n = (m.val : ℝ) := by
    intro i j n hne
    have hn : n ≠ 0 := fun h => hne ⟨(hsub j).trans (hsub i).symm, h⟩
    have h2 := hzero n
    rw [hTU n hn, hFd] at h2
    simp only [if_neg hn] at h2
    obtain ⟨m, hm⟩ := D.eq _ (hsnn n) h2.symm
    exact ⟨m, (hs i j n).trans hm⟩
  have h2 : ∀ k : Fin 2 → ℤ, k ≠ 0 → RadialPair.sfac (upt C) (dvec (nbasis C) k) = 0 ∨
      ∃ m : Node, b * ‖dvec (nbasis C) k‖ ^ 2 = (m.val : ℝ) := by
    intro k hk
    have h3 : g k = 0 := by
      have h4 := hgs.le_tsum k (fun m _ => hgnn m)
      exact le_antisymm (h4.trans hg00.le) (hgnn k)
    rcases mul_eq_zero.mp h3 with h | h
    · have hpos : 0 < b * ‖dvec (nbasis C) k‖ ^ 2 :=
        mul_pos b_pos (pow_pos (norm_pos_iff.mpr (mt (dvec_eq_zero_iff _ _).mp hk)) 2)
      exact Or.inr (D.g_eq _ hpos h)
    · exact Or.inl (Complex.normSq_eq_zero.mp h)
  have hopt := optimal_of_contacts C D0.toAuxData h1 h2
  have hrange : Set.range μ = C.carrier := by
    ext z
    rw [hcar, hmemB]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, hι k⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨k, hk⟩ := hsurj n
      exact ⟨k, by rw [← hι, hk]⟩
  obtain ⟨φ, hφ⟩ := hopt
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

end Soft

end LJ.Local
