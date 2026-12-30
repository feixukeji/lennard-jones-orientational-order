import LJLow.CrOutside

/-! # Lemma 11.6. Hessian comparison by polarization -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement
variable {N : ℕ} {m n ℓ t M : ℝ} {x u v : Mob N} {S : Finset Site}

lemma polar (H : Mob N →L[ℝ] Mob N →L[ℝ] ℝ) (u v : Mob N) (t : ℝ) :
    let r := u - v
    let a := t • (u + v)
    4 * t * (H u u - H v v) = H (a + r) (a + r) - H (a - r) (a - r) := by
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,
    smul_apply,smul_eq_mul]
  ring

private lemma combine {r : Mob N} (hu : IsolatedMotion ℓ x u) (hv : ∀ i, ‖v i‖ ≤ ‖u i‖)
    (hr : ∀ i, ‖r i‖ ≤ ‖u i‖) (hM : ∀ i, ‖u i‖ ≤ M) (ht : 0 < t) (ht' : t ≤ 1) :
    let a := t • (u + v) + r
    IsolatedMotion ℓ x a ∧ (∀ i, ‖a i‖ ≤ 3 * M) ∧
    sqLength a ≤ 8 * t ^ 2 * sqLength u + 2 * sqLength r := by
  let a := t • (u + v) + r
  have h : ∀ i, ‖a i‖ ≤ 2 * t * ‖u i‖ + ‖r i‖ := by
    intro i
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [Pi.smul_apply,Pi.add_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    linarith only [mul_le_mul_of_nonneg_left ((norm_add_le (u i) (v i)).trans
      (add_le_add_right (hv i) _)) ht.le]
  refine ⟨fun i hi => hu i (fun he => ?_), fun i => ?_, ?_⟩
  · have h1 := h i
    rw [he,norm_zero,mul_zero,zero_add] at h1
    exact hi (norm_le_zero_iff.mp (h1.trans ((hr i).trans (by rw [he,norm_zero]))))
  · linarith only [h i,hr i,hM i,mul_le_mul_of_nonneg_right ht' (norm_nonneg (u i))]
  · unfold sqLength
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h i) 2, sq_nonneg (2*t*‖u i‖ - ‖r i‖)]

theorem schur_difference (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Finset Site) (N : ℕ) (x u v : Mob N) (M t : ℝ),
    x ∈ confs (voronoiUnion ℓ S) N → Function.Injective x → IsolatedMotion ℓ x u →
    (∀ i, ‖u i‖ ≤ M) → (∀ i, v i = u i ∨ v i = 0) → 0 < t → t ≤ 1 →
    let H := fderiv ℝ (fderiv ℝ (frozenEnergy m n ℓ S)) x
    2 * t * (H u u - H v v) ≤
      A * (8 * t ^ 2 * sqLength u + 2 * sqLength (u - v) + (3*M)^2 * (crowd ℓ x).card) := by
  obtain ⟨A,hA,h⟩ := hessian_schur_core hn hm hl
  refine ⟨A,hA,?_⟩
  intro S N x u v M t hx hi hu hM hv ht ht'
  let H := fderiv ℝ (fderiv ℝ (frozenEnergy m n ℓ S)) x
  let a := t • (u + v)
  have hv' : ∀ i, ‖v i‖ ≤ ‖u i‖ := fun i => by
    rcases hv i with e|e <;> simp [e]
  have hr : ∀ i, ‖(u - v) i‖ ≤ ‖u i‖ := fun i => by
    rcases hv i with e|e <;> simp [e]
  have hb : ∀ r : Mob N, (∀ i, ‖r i‖ ≤ ‖u i‖) → sqLength r = sqLength (u - v) →
      |H (a + r) (a + r)| ≤ A * (8 * t ^ 2 * sqLength u + 2 * sqLength (u - v) +
      (3*M)^2 * (crowd ℓ x).card) := by
    intro r hr' he
    obtain ⟨h1,h2,h3⟩ := combine hu hv' hr' hM ht ht'
    unfold H
    rw [frozenHess_pairs hn hm hl hx hi]
    rw [he] at h3
    exact (h S N x (a+r) _ (crowd ℓ x) hx (crowd_sep _ _) h1 h2).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left h3 _) hA)
  have h1 := (abs_le.mp (hb (u-v) hr rfl)).2
  have h2 := (abs_le.mp (hb (-(u-v)) (fun i => by rw [Pi.neg_apply,norm_neg]; exact hr i) (by simp only [sqLength,Pi.neg_apply,norm_neg]))).1
  rw [← sub_eq_add_neg] at h2
  have hp := polar H u v t
  dsimp only at hp ⊢
  unfold a at h1 h2
  linarith only [h1,h2,hp]

end LJ.Low.Index
