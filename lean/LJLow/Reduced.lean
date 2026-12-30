import LJLow.Rim
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Reduced bases of sublattices

A subgroup `Γ` of finite index in `ℤ²` has a basis `γ₁, γ₂` with `|γ₁| |γ₂| ≤ N` (`N` the index, for the unit
lattice).  So the torus has a fundamental domain whose boundary is short if the vectors of `Γ` are long.
-/

open MeasureTheory Set Filter Topology

namespace LJ.Low

open LJ LowStatement

/-- The quadratic form of the lattice. -/
def qf (p : Site) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

/-- Twice the inner product. -/
def bl (p q : Site) : ℤ := 2 * p.1 * q.1 + p.1 * q.2 + p.2 * q.1 + 2 * p.2 * q.2

/-- The determinant. -/
def dt (p q : Site) : ℤ := p.1 * q.2 - p.2 * q.1

lemma qf_pos {p : Site} (h : p ≠ 0) : 0 < qf p := by
  have h1 : 4 * qf p = (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 := by unfold qf; ring
  by_contra hc
  push Not at hc
  have h2 : p.2 = 0 := by nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]
  have h3 : p.1 = 0 := by rw [h2] at h1; nlinarith [sq_nonneg p.1]
  exact h (Prod.ext h3 h2)

lemma norm_sq_tri (ℓ : ℝ) (p : Site) : ‖triPoint ℓ p‖ ^ 2 = ℓ ^ 2 * (qf p : ℝ) := by
  rw [norm_triPoint_sq, hexNat_cast]
  unfold qf; push_cast; ring

lemma bl_dt (p q : Site) : 4 * qf p * qf q - bl p q ^ 2 = 3 * dt p q ^ 2 := by unfold qf bl dt; ring

lemma exists_round (x : ℤ) {D : ℤ} (hD : D ≠ 0) : ∃ i : ℤ, 2 * |x - i * D| ≤ |D| := by
  refine ⟨round ((x : ℚ) / D), ?_⟩
  have h1 := abs_sub_round ((x : ℚ) / D)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have h2 : ((x : ℚ) - round ((x : ℚ) / D) * D) = ((x : ℚ) / D - round ((x : ℚ) / D)) * D := by field_simp
  have h3 : (2 * |(x : ℚ) - round ((x : ℚ) / D) * D| : ℚ) ≤ |(D : ℚ)| := by
    rw [h2, abs_mul]
    nlinarith [abs_nonneg (D : ℚ)]
  exact_mod_cast h3

/-- A minimal element. -/
lemma exists_min_qf {A : Set Site} (hA : A.Nonempty) (h0 : (0 : Site) ∉ A) : ∃ p ∈ A, ∀ q ∈ A, qf p ≤ qf q := by
  obtain ⟨p, hp, h⟩ := (measure fun p : Site => (qf p).toNat).wf.has_min A hA
  refine ⟨p, hp, fun q hq => ?_⟩
  have h1 := h q hq
  have h2 := qf_pos fun h => h0 (h ▸ hp)
  have h3 := qf_pos fun h => h0 (h ▸ hq)
  change ¬ (qf q).toNat < (qf p).toNat at h1
  omega

section
variable (Γ : AddSubgroup Site) (hΓ : Γ.index ≠ 0)
include hΓ

/-- **A reduced basis.** -/
theorem exists_reduced : ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ dt γ₁ γ₂ ≠ 0 ∧ qf γ₁ * qf γ₂ ≤ dt γ₁ γ₂ ^ 2 ∧
    ∀ p ∈ Γ, ∃ i j : ℤ, p = i • γ₁ + j • γ₂ := by
  have hN : (Γ.index : ℤ) ≠ 0 := by exact_mod_cast hΓ
  have hx : ((Γ.index : ℤ), (0 : ℤ)) ∈ Γ := by
    have := Γ.nsmul_index_mem ((1 : ℤ), (0 : ℤ))
    simpa using this
  have hy : ((0 : ℤ), (Γ.index : ℤ)) ∈ Γ := by
    have := Γ.nsmul_index_mem ((0 : ℤ), (1 : ℤ))
    simpa using this
  obtain ⟨g, ⟨hg, hg0⟩, hmin⟩ := exists_min_qf (A := {p | p ∈ Γ ∧ p ≠ 0})
    ⟨((Γ.index : ℤ), (0 : ℤ)), hx, fun h => hN (congrArg Prod.fst h)⟩ (fun h => h.2 rfl)
  have hdt0 : dt g 0 = 0 := by simp [dt]
  obtain ⟨h, ⟨hh, hh0⟩, hmin'⟩ := exists_min_qf (A := {p | p ∈ Γ ∧ dt g p ≠ 0}) (by
      by_cases h1 : g.1 = 0
      · refine ⟨((Γ.index : ℤ), (0 : ℤ)), hx, ?_⟩
        have h2 : g.2 ≠ 0 := fun h2 => hg0 (Prod.ext h1 h2)
        simp only [dt, mul_zero, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero h2 hN)
      · refine ⟨((0 : ℤ), (Γ.index : ℤ)), hy, ?_⟩
        simp only [dt, mul_zero, sub_zero]
        exact mul_ne_zero h1 hN) (fun h => h.2 hdt0)
  have hh1 : h ≠ 0 := fun h1 => hh0 (by rw [h1]; exact hdt0)
  have q1 := qf_pos hg0
  have q2 := qf_pos hh1
  have q12 : qf g ≤ qf h := hmin h ⟨hh, hh1⟩
  have b1 : bl g h ≤ qf g := by
    have h2 := hmin' (h - g) ⟨Γ.sub_mem hh hg, by
      have : dt g (h - g) = dt g h := by simp only [dt, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact hh0⟩
    have h3 : qf (h - g) = qf h - bl g h + qf g := by simp only [qf, bl, Prod.fst_sub, Prod.snd_sub]; ring
    omega
  have b2 : -bl g h ≤ qf g := by
    have h2 := hmin' (h + g) ⟨Γ.add_mem hh hg, by
      have : dt g (h + g) = dt g h := by simp only [dt, Prod.fst_add, Prod.snd_add]; ring
      rw [this]; exact hh0⟩
    have h3 : qf (h + g) = qf h + bl g h + qf g := by simp only [qf, bl, Prod.fst_add, Prod.snd_add]; ring
    omega
  refine ⟨g, hg, h, hh, hg0, hh1, hh0, ?_, fun p hp => ?_⟩
  · have h2 := bl_dt g h
    nlinarith
  · obtain ⟨i, hi⟩ := exists_round (dt p h) hh0
    obtain ⟨j, hj⟩ := exists_round (dt g p) hh0
    refine ⟨i, j, ?_⟩
    set r := p - (i • g + j • h) with hr
    have hrΓ : r ∈ Γ := Γ.sub_mem hp (Γ.add_mem (Γ.zsmul_mem hg i) (Γ.zsmul_mem hh j))
    set D := dt g h with hD
    have r1 : r.1 = p.1 - (i * g.1 + j * h.1) := by simp [hr]
    have r2 : r.2 = p.2 - (i * g.2 + j * h.2) := by simp [hr]
    have ha : dt r h = dt p h - i * D := by simp only [dt, r1, r2, hD]; ring
    have hb : dt g r = dt g p - j * D := by simp only [dt, r1, r2, hD]; ring
    rw [← ha] at hi
    rw [← hb] at hj
    have hq : D ^ 2 * qf r = dt r h ^ 2 * qf g + dt r h * dt g r * bl g h + dt g r ^ 2 * qf h := by
      simp only [hD, dt, qf, bl]; ring
    have hD0 : 0 < D ^ 2 := by positivity
    have ha2 : 4 * dt r h ^ 2 ≤ D ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hi 2
      rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have hb2 : 4 * dt g r ^ 2 ≤ D ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hj 2
      rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have hab : 4 * (dt r h * dt g r * bl g h) ≤ D ^ 2 * qf g := by
      have h1 : 4 * (|dt r h| * |dt g r|) ≤ D ^ 2 := by
        have := mul_le_mul hi hj (by positivity) (abs_nonneg _)
        rw [← abs_mul, ← pow_two, abs_of_pos hD0] at this
        linarith
      have h2 : |bl g h| ≤ qf g := abs_le.mpr ⟨by linarith, b1⟩
      calc 4 * (dt r h * dt g r * bl g h) ≤ 4 * |dt r h * dt g r * bl g h| := by linarith [le_abs_self (dt r h * dt g r * bl g h)]
        _ = 4 * (|dt r h| * |dt g r|) * |bl g h| := by rw [abs_mul, abs_mul]; ring
        _ ≤ D ^ 2 * qf g := mul_le_mul h1 h2 (abs_nonneg _) hD0.le
    have hr0 : r = 0 := by
      by_contra hne
      have q3 := qf_pos hne
      by_cases hb0 : dt g r = 0
      · have h1 := hmin r ⟨hrΓ, hne⟩
        rw [hb0] at hq
        nlinarith
      · have h1 := hmin' r ⟨hrΓ, hb0⟩
        nlinarith
    exact sub_eq_zero.mp hr0

omit hΓ in
/-- The index is the determinant of a basis. -/
lemma index_eq {g h : Site} (hg : g ∈ Γ) (hh : h ∈ Γ) (hd : dt g h ≠ 0) (hs : ∀ p ∈ Γ, ∃ i j : ℤ, p = i • g + j • h) :
    Γ.index = (dt g h).natAbs := by
  have hli : LinearIndependent ℤ ![(⟨g, hg⟩ : Γ), ⟨h, hh⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg Subtype.val hst
    have h1 : s * g.1 + t * h.1 = 0 := by have := congrArg Prod.fst h0; simpa using this
    have h2 : s * g.2 + t * h.2 = 0 := by have := congrArg Prod.snd h0; simpa using this
    constructor
    · have : s * dt g h = 0 := by unfold dt; linear_combination h.2 * h1 - h.1 * h2
      exact (mul_eq_zero.mp this).resolve_right hd
    · have : t * dt g h = 0 := by unfold dt; linear_combination g.1 * h2 - g.2 * h1
      exact (mul_eq_zero.mp this).resolve_right hd
  let B : Module.Basis (Fin 2) ℤ Γ := Module.Basis.mk hli (by
    rintro ⟨p, hp⟩ -
    obtain ⟨i, j, hij⟩ := hs p hp
    have : (⟨p, hp⟩ : Γ) = i • ⟨g, hg⟩ + j • ⟨h, hh⟩ := Subtype.ext (by simpa using hij)
    rw [this]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
  have h1 := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ) Γ B
  rw [h1]
  congr 1
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [B, Module.Basis.mk_apply, Module.Basis.toMatrix_apply]
  simp [dt]
  ring

end

end LJ.Low