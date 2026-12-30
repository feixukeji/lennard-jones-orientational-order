import LJLow.VarS

/-!
# The variance inequality for one slice, continued
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ

/-- What is needed about the energy `Φ` and the excess `D` as functions of the particles in the slice. -/
structure SliceHyp {σ : Type*} [Fintype σ] (ρ K₃ CS G : ℝ) (P : σ → Fin 2 → ℤ) (Φ D : (σ → Plane) → ℝ) : Prop where
  mΦ : Measurable Φ
  mD : Measurable D
  D0 : ∀ u, KU ρ P u → 0 ≤ D u
  bD : ∃ M, ∀ u, KU ρ P u → D u ≤ M
  bΦ : ∃ M, ∀ u, KU ρ P u → |Φ u| ≤ M
  lin : ∀ c, (∀ k, |cc ρ P c k| ≤ 1) → ∃ L : (σ → Plane) →ₗ[ℝ] ℝ,
    (∀ w : σ → Plane, (∀ k : σ × Fin 2, |w k.1 k.2| ≤ 2 * ρ) → L w ≤ G) ∧
    ∀ (w : σ → Plane) (ε p q : ℝ), PQ ε p q → KU ρ P (c + w) → KU ρ P (c + p⁻¹ • w) → KU ρ P (c + q⁻¹ • w) →
      (p ^ 2 * Φ (c + p⁻¹ • w) + q ^ 2 * Φ (c + q⁻¹ • w)) / 2 - Φ (c + w) ≤
        -((1 - (p + q) / 2) * L w) + ε ^ 2 * K₃ * ∑ i, ‖w i‖ ^ 2
  str : ∀ u u', KU ρ P u → KU ρ P u' → ∑ i, ‖u i - u' i‖ ^ 2 ≤ CS * (D u + D u')

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ρ : ℝ} {P : σ → Fin 2 → ℤ}

lemma cc_add_smul (u w : σ → Plane) (r : ℝ) (k : σ × Fin 2) : cc ρ P (u + r • w) k = cc ρ P u k + r * (w k.1 k.2 / ρ) := by
  unfold cc
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma sum_coord (hρ : 0 < ρ) (w : σ → Plane) : ∑ k : σ × Fin 2, (w k.1 k.2 / ρ) ^ 2 = (∑ i, ‖w i‖ ^ 2) / ρ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, norm_two]; ring

lemma lin_coord (L : (σ → Plane) →ₗ[ℝ] ℝ) (w : σ → Plane) :
    L w = ∑ k : σ × Fin 2, w k.1 k.2 * L (Pi.single k.1 (EuclideanSpace.single k.2 (1 : ℝ))) := by
  have h1 : w = ∑ k : σ × Fin 2, w k.1 k.2 • (Pi.single k.1 (EuclideanSpace.single k.2 (1 : ℝ)) : σ → Plane) := by
    funext i
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · ext a
      rw [Fin.sum_univ_two]
      fin_cases a <;> simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  conv_lhs => rw [h1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

/-- The loss from the cutoffs. -/
lemma cut_point (hρ : 0 < ρ) {ε p q : ℝ} (h : PQ ε p q) (h4 : ε ≤ 1 / 4) {κ : ℝ} (hκ : 0 < κ) {c u : σ → Plane}
    (hc : ∀ k, |cc ρ P c k| ≤ 1) (hu : KU ρ P u) :
    bump ρ P u ≤ (∏ k, qc (cc ρ P (c + p⁻¹ • (u - c)) k)) * (∏ k, qc (cc ρ P (c + q⁻¹ • (u - c)) k)) +
      (300 * ε ^ 2 / (κ * ρ ^ 2) * (bump ρ P u * ∑ i, ‖u i - c i‖ ^ 2) + (300 * ε ^ 2 * κ + 24000 * ε ^ 4) * bad ρ P u) := by
  have hε := h.e0
  set w := u - c with hw
  have hD : ∀ r : ℝ, c + r • w = u + (r - 1) • w := fun r => by rw [sub_smul, one_smul, hw]; abel
  have hθ : ∀ k : σ × Fin 2, |w k.1 k.2 / ρ| ≤ 2 := fun k => by
    have e : w k.1 k.2 / ρ = cc ρ P u k - cc ρ P c k := by unfold cc; rw [hw]; simp only [Pi.sub_apply, PiLp.sub_apply]; ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [(hu k).le, hc k])
  obtain ⟨θ, hθd⟩ : ∃ θ : σ × Fin 2 → ℝ, θ = fun k : σ × Fin 2 => |w k.1 k.2 / ρ| := ⟨_, rfl⟩
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => by rw [hθd]; exact abs_nonneg _
  have hθ2 : ∀ k, θ k ≤ 2 := fun k => by rw [hθd]; exact hθ k
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε16 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have main := prod_cut (Finset.univ : Finset (σ × Fin 2)) (x := fun k => qc (cc ρ P u k) ^ 2)
    (X := fun k => qc (cc ρ P (c + p⁻¹ • w) k) * qc (cc ρ P (c + q⁻¹ • w) k))
    (e := fun k => 300 * ε ^ 2 / κ * (qc (cc ρ P u k) ^ 2 * θ k ^ 2) + (300 * ε ^ 2 * κ + 24000 * ε ^ 4))
    (fun k _ => sq_nonneg _) (fun k _ => mul_nonneg (qq_nonneg _) (qq_nonneg _)) (fun k _ => by have := hθ0 k; positivity)
    (fun k _ => by
      have h1 := hθ0 k
      have h2 := hθ2 k
      have q0 := qq_nonneg (cc ρ P u k)
      have q1 := qq_le_one (cc ρ P u k)
      have a1 : |cc ρ P (c + p⁻¹ • w) k - cc ρ P u k| ≤ ε * θ k := by
        rw [hD, cc_add_smul, add_sub_cancel_left, abs_mul, hθd]
        exact mul_le_mul_of_nonneg_right h.pi_mem (abs_nonneg _)
      have a2 : |cc ρ P (c + q⁻¹ • w) k - cc ρ P u k| ≤ ε * θ k := by
        rw [hD, cc_add_smul, add_sub_cancel_left, abs_mul, hθd]
        exact mul_le_mul_of_nonneg_right h.qi_mem (abs_nonneg _)
      have a3 : |cc ρ P (c + p⁻¹ • w) k + cc ρ P (c + q⁻¹ • w) k - 2 * cc ρ P u k| ≤ 8 * ε ^ 2 * θ k := by
        rw [hD, hD, cc_add_smul, cc_add_smul, show cc ρ P u k + (p⁻¹ - 1) * (w k.1 k.2 / ρ) + (cc ρ P u k + (q⁻¹ - 1) * (w k.1 k.2 / ρ)) -
          2 * cc ρ P u k = (p⁻¹ + q⁻¹ - 2) * (w k.1 k.2 / ρ) by ring, abs_mul, hθd]
        exact mul_le_mul_of_nonneg_right (h.pqi_mem h4) (abs_nonneg _)
      have b := qq_cut (show 0 ≤ 8 * ε ^ 2 * θ k by positivity) (by nlinarith) a1 a2 a3
      refine b.trans (add_le_add le_rfl ?_)
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = qc (cc ρ P u k) := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z, z = θ k := ⟨_, rfl⟩
      rw [← hQ] at q0 q1 ⊢
      rw [← hz] at h1 h2 ⊢
      have c1 : (ε * z) ^ 2 + 8 * ε ^ 2 * z ≤ 10 * ε ^ 2 * z := by nlinarith [mul_nonneg hε2.le h1]
      have c0 : 0 ≤ (ε * z) ^ 2 + 8 * ε ^ 2 * z := by positivity
      have c2 : ((ε * z) ^ 2 + 8 * ε ^ 2 * z) ^ 2 ≤ 400 * ε ^ 4 := by
        calc _ ≤ (10 * ε ^ 2 * z) ^ 2 := pow_le_pow_left₀ c0 c1 2
          _ = 100 * ε ^ 4 * z ^ 2 := by ring
          _ ≤ 100 * ε ^ 4 * 4 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = _ := by ring
      have c3 : Q * ((ε * z) ^ 2 + 8 * ε ^ 2 * z) ≤ Q * (10 * ε ^ 2 * z) := mul_le_mul_of_nonneg_left c1 q0
      have c4 : 2 * (Q * z) ≤ Q ^ 2 * z ^ 2 / κ + κ := by
        rw [← sub_nonneg]
        have : Q ^ 2 * z ^ 2 / κ + κ - 2 * (Q * z) = (Q * z - κ) ^ 2 / κ := by field_simp; ring
        rw [this]; positivity
      have c5 := mul_le_mul_of_nonneg_left c4 (show 0 ≤ 300 * ε ^ 2 by positivity)
      have c6 : 300 * ε ^ 2 * (Q ^ 2 * z ^ 2 / κ + κ) = 300 * ε ^ 2 / κ * (Q ^ 2 * z ^ 2) + 300 * ε ^ 2 * κ := by ring
      nlinarith)
  rw [Finset.prod_mul_distrib] at main
  refine main.trans (add_le_add le_rfl (le_of_eq ?_))
  have e1 : ∀ k : σ × Fin 2, (300 * ε ^ 2 / κ * (qc (cc ρ P u k) ^ 2 * θ k ^ 2) + (300 * ε ^ 2 * κ + 24000 * ε ^ 4)) *
      ∏ l ∈ Finset.univ.erase k, qc (cc ρ P u l) ^ 2 = 300 * ε ^ 2 / κ * bump ρ P u * (w k.1 k.2 / ρ) ^ 2 +
      (300 * ε ^ 2 * κ + 24000 * ε ^ 4) * ∏ l ∈ Finset.univ.erase k, qc (cc ρ P u l) ^ 2 := fun k => by
    have : bump ρ P u = qc (cc ρ P u k) ^ 2 * ∏ l ∈ Finset.univ.erase k, qc (cc ρ P u l) ^ 2 :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    rw [this, hθd]; simp only [sq_abs]; ring
  have e2 : bad ρ P u = ∑ k, ∏ l ∈ Finset.univ.erase k, qc (cc ρ P u l) ^ 2 :=
    Finset.sum_congr rfl fun k _ => ite_eq_left (hu k)
  simp_rw [e1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_coord hρ, e2]
  have e3 : ∀ i, w i = u i - c i := fun i => rfl
  simp_rw [e3]
  field_simp

lemma amgm {β a b : ℝ} (hβ : 0 < β) : a * b ≤ β / 2 * a ^ 2 + β⁻¹ / 2 * b ^ 2 := by
  rw [← sub_nonneg]
  have : β / 2 * a ^ 2 + β⁻¹ / 2 * b ^ 2 - a * b = (β * a - b) ^ 2 / (2 * β) := by field_simp; ring
  rw [this]; positivity

variable {t K₃ CS G : ℝ} {Φ D : (σ → Plane) → ℝ}

/-- The pointwise inequality. -/
lemma slice_point (hρ : 0 < ρ) (ht : 0 < t) (hG : 0 ≤ G) (hK : 0 ≤ K₃) {ε p q : ℝ} (h : PQ ε p q) (h4 : ε ≤ 1 / 4)
    (hεG : t * ε ^ 2 * G ≤ 1) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) {c : σ → Plane} (hc : ∀ k, |cc ρ P c k| ≤ 1)
    {L : (σ → Plane) →ₗ[ℝ] ℝ} (hL : ∀ w : σ → Plane, (∀ k : σ × Fin 2, |w k.1 k.2| ≤ 2 * ρ) → L w ≤ G)
    (hLw : ∀ w : σ → Plane, KU ρ P (c + w) → KU ρ P (c + p⁻¹ • w) → KU ρ P (c + q⁻¹ • w) →
      (p ^ 2 * Φ (c + p⁻¹ • w) + q ^ 2 * Φ (c + q⁻¹ • w)) / 2 - Φ (c + w) ≤
        -((1 - (p + q) / 2) * L w) + ε ^ 2 * K₃ * ∑ i, ‖w i‖ ^ 2) (u : σ → Plane) :
    bump ρ P u * Real.exp (-t * Φ u) + t * (1 - (p + q) / 2) * (bump ρ P u * Real.exp (-t * Φ u) * L (u - c)) -
      (t * ε ^ 2 * K₃ + 600 * ε ^ 2 / (κ * ρ ^ 2)) * (bump ρ P u * Real.exp (-t * Φ u) * ∑ i, ‖u i - c i‖ ^ 2) -
      (600 * ε ^ 2 * κ + 48000 * ε ^ 4) * (bad ρ P u * Real.exp (-t * Φ u)) ≤
    β / 2 * (bump ρ P (c + p⁻¹ • (u - c)) * Real.exp (-(t * p ^ 2) * Φ (c + p⁻¹ • (u - c)))) +
      β⁻¹ / 2 * (bump ρ P (c + q⁻¹ • (u - c)) * Real.exp (-(t * q ^ 2) * Φ (c + q⁻¹ • (u - c)))) := by
  have hε := h.e0
  have rhs0 : 0 ≤ β / 2 * (bump ρ P (c + p⁻¹ • (u - c)) * Real.exp (-(t * p ^ 2) * Φ (c + p⁻¹ • (u - c)))) +
      β⁻¹ / 2 * (bump ρ P (c + q⁻¹ • (u - c)) * Real.exp (-(t * q ^ 2) * Φ (c + q⁻¹ • (u - c)))) := by
    have := bump_nonneg (ρ := ρ) (P := P) (c + p⁻¹ • (u - c))
    have := bump_nonneg (ρ := ρ) (P := P) (c + q⁻¹ • (u - c))
    positivity
  by_cases hu : KU ρ P u
  swap
  · rw [bump_zero hu, bad_zero hu]; simpa using rhs0
  have cp := cut_point hρ h h4 hκ hc hu
  have hb := bump_nonneg (ρ := ρ) (P := P) u
  have hbd := bad_nonneg (ρ := ρ) (P := P) u
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-t * Φ u) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ i, ‖u i - c i‖ ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨S, hS⟩ : ∃ S, S = 300 * ε ^ 2 / (κ * ρ ^ 2) * (bump ρ P u * W) + (300 * ε ^ 2 * κ + 24000 * ε ^ 4) * bad ρ P u := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ k, qc (cc ρ P (c + p⁻¹ • (u - c)) k) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∏ k, qc (cc ρ P (c + q⁻¹ • (u - c)) k) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact Finset.prod_nonneg fun _ _ => qq_nonneg _
  have hB0 : 0 ≤ B := by rw [hB]; exact Finset.prod_nonneg fun _ _ => qq_nonneg _
  rw [← hW, ← hS, ← hA, ← hB] at cp
  obtain ⟨y, hy⟩ : ∃ y, y = t * (1 - (p + q) / 2) * L (u - c) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = t * ε ^ 2 * K₃ * W := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hy1 : y ≤ 1 := by
    have h1 : L (u - c) ≤ G := hL _ fun k => by
      have e : (u - c) k.1 k.2 = ρ * (cc ρ P u k - cc ρ P c k) := by
        unfold cc; simp only [Pi.sub_apply, PiLp.sub_apply]; field_simp; ring
      rw [e, abs_mul, abs_of_pos hρ, mul_comm 2 ρ]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [(hu k).le, hc k])) hρ.le
    have h2 := h.lam_nonneg
    have h3 := h.lam_le
    calc y ≤ t * (1 - (p + q) / 2) * G := by rw [hy]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ t * ε ^ 2 * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 ht.le) hG
      _ ≤ 1 := hεG
  have lhs : bump ρ P u * Real.exp (-t * Φ u) + t * (1 - (p + q) / 2) * (bump ρ P u * Real.exp (-t * Φ u) * L (u - c)) -
      (t * ε ^ 2 * K₃ + 600 * ε ^ 2 / (κ * ρ ^ 2)) * (bump ρ P u * Real.exp (-t * Φ u) * ∑ i, ‖u i - c i‖ ^ 2) -
      (600 * ε ^ 2 * κ + 48000 * ε ^ 4) * (bad ρ P u * Real.exp (-t * Φ u)) = E * (bump ρ P u * (1 + y - z) - 2 * S) := by
    rw [← hE, ← hW, hy, hz, hS]; ring
  rw [lhs]
  have sq1 : ∀ v : σ → Plane, bump ρ P v = (∏ k, qc (cc ρ P v k)) ^ 2 := fun v => Finset.prod_pow _ _ _
  by_cases hAB : A * B = 0
  · refine le_trans ?_ rhs0
    rw [hAB, zero_add] at cp
    refine mul_nonpos_of_nonneg_of_nonpos hE0.le ?_
    nlinarith [mul_nonneg hb hz0, mul_nonneg hb (show 0 ≤ 1 - y by linarith)]
  · have hA1 : A ≠ 0 := left_ne_zero_of_mul hAB
    have hB1 : B ≠ 0 := right_ne_zero_of_mul hAB
    have kA : KU ρ P (c + p⁻¹ • (u - c)) := fun k => abs_lt_of_qq fun h0 => hA1 (by
      rw [hA]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
    have kB : KU ρ P (c + q⁻¹ • (u - c)) := fun k => abs_lt_of_qq fun h0 => hB1 (by
      rw [hB]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
    have h5 := hLw (u - c) (by rwa [add_sub_cancel]) kA kB
    rw [add_sub_cancel] at h5
    set Φp := Φ (c + p⁻¹ • (u - c)) with hΦp
    set Φq := Φ (c + q⁻¹ • (u - c)) with hΦq
    have h6 : E * Real.exp (y - z) ≤ Real.exp (-(t * p ^ 2) * Φp / 2) * Real.exp (-(t * q ^ 2) * Φq / 2) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h7 := mul_le_mul_of_nonneg_left h5 ht.le
      have h8 : ∑ i, ‖(u - c) i‖ ^ 2 = W := by rw [hW]; rfl
      rw [h8] at h7
      have h9 : t * ((p ^ 2 * Φp + q ^ 2 * Φq) / 2 - Φ u) = t * p ^ 2 * Φp / 2 + t * q ^ 2 * Φq / 2 - t * Φ u := by ring
      have h10 : t * (-((1 - (p + q) / 2) * L (u - c)) + ε ^ 2 * K₃ * W) = -y + z := by rw [hy, hz]; ring
      rw [h9, h10] at h7
      linarith
    have h9 := amgm (a := A * Real.exp (-(t * p ^ 2) * Φp / 2)) (b := B * Real.exp (-(t * q ^ 2) * Φq / 2)) hβ
    have e1 : ∀ x y : ℝ, (x * Real.exp (y / 2)) ^ 2 = x ^ 2 * Real.exp y := fun x y => by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [e1, e1, hA, hB, ← sq1, ← sq1, ← hA, ← hB] at h9
    refine le_trans ?_ h9
    have h10 : A * B * (E * Real.exp (y - z)) ≤ A * Real.exp (-(t * p ^ 2) * Φp / 2) * (B * Real.exp (-(t * q ^ 2) * Φq / 2)) := by
      have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hA0 hB0)
      calc _ ≤ _ := this
        _ = _ := by ring
    refine le_trans ?_ h10
    have h11 := Real.add_one_le_exp (y - z)
    have h12 : bump ρ P u * (1 + y - z) - 2 * S ≤ A * B * Real.exp (y - z) := by
      rcases le_total (1 + y - z) 0 with h0 | h0
      · have : bump ρ P u * (1 + y - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb h0
        have : 0 ≤ A * B * Real.exp (y - z) := by positivity
        linarith
      · have k1 := mul_le_mul_of_nonneg_left h11 (mul_nonneg hA0 hB0)
        have k2 := mul_le_mul_of_nonneg_right cp h0
        have k3 : S * (1 + y - z) ≤ S * 2 := mul_le_mul_of_nonneg_left (by linarith) hS0
        have k4 : (A * B + S) * (1 + y - z) = A * B * (y - z + 1) + S * (1 + y - z) := by ring
        rw [k4] at k2
        linarith
    calc _ ≤ E * (A * B * Real.exp (y - z)) := mul_le_mul_of_nonneg_left h12 hE0.le
      _ = _ := by ring

end

end LJ.Low