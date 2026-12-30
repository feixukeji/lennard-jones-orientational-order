import Order.FaceWindow

/-! Control the difference between a fitted rotation and the frame at
the centre of each chart. The sum is over charts, at a fixed scale. -/
noncomputable section
open LJ Real Finset
namespace Orient.Rec.Fibre.Mesh
open Concrete

variable {ι : Type} [Fintype ι]

private lemma two_axes (P : ι → Patch) {n : ℕ} (hn : 0 < n)
    (B A : ι → Rigid.Op) {E : ℝ}
    (b : ∑ i, faceSum n (P i) (loss (B i)) ≤ n^2*E)
    (a : ∑ i, faceSum (2*n) (P i) (loss (A i)) ≤ ((2*n:ℕ):ℝ)^2*E) :
    ∑ i, ‖A i - B i‖^2 ≤ 10*E := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  rw [mul_sum]
  refine (sum_le_sum fun i _ => compare_axes n (P i) (A i) (B i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have u := (sum_le_sum (s := univ) fun i _ => face_mono
    (show n ≤ 2*n by omega) (P i) (A i)).trans a
  push_cast at u
  linarith only [u,b]

theorem fit_scales {C E : ℝ} (rig : DiscreteRigidity C)
    (P : ι → Patch) (B : ι → Rigid.Op) (he : 0 ≤ E) (k : ℕ)
    (centre : ∑ i, ‖face (P i) 0 - B i‖^2 ≤ E)
    (cost : ∀ j ≤ k, C*(∑ i, faceSum (2^j) (P i) strain) ≤ ((2:ℝ)^j)^2*E) :
    ∃ A : ι → Rigid.Op,
      (∑ i, faceSum (2^k) (P i) (loss (A i))) ≤ ((2:ℝ)^k)^2*E ∧
      (∑ i, ‖A i-B i‖^2) ≤ 20*(2*2^k-1)*E := by
  have fit (j) (hj : j ≤ k) : ∃ A : ι → Rigid.Op,
      ∑ i, faceSum (2^j) (P i) (loss (A i)) ≤ ((2:ℝ)^j)^2*E := by
    choose θ h using fun i => rig (2*2^j+1) (by omega) (window (P i) (origin (2^j)))
    refine ⟨fun i => Rigid.Q (θ i),le_trans ?_ (cost j hj)⟩
    rw [mul_sum]
    exact sum_le_sum fun i _ => h i
  have tri (A G : ι → Rigid.Op) :
      ∑ i, ‖A i-B i‖^2 ≤ 2*(∑ i, ‖A i-G i‖^2) + 2*∑ i, ‖G i-B i‖^2 := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub (A i) (G i) (B i)) 2,
      sq_nonneg (‖A i-G i‖-‖G i-B i‖)]
  clear cost
  induction k with
  | zero =>
    obtain ⟨A,h⟩ := fit 0 le_rfl
    refine ⟨A,h,(tri A (fun i => face (P i) 0)).trans ?_⟩
    have r := (sum_le_sum (s := univ) fun i _ =>
      (norm_sub_rev (A i) (face (P i) 0) ▸ face_zero (2^0) (P i) (A i) :
        ‖A i-face (P i) 0‖^2 ≤ _)).trans h
    norm_num at r ⊢
    linarith
  | succ k ih =>
    obtain ⟨A,a⟩ := fit (k+1) le_rfl
    obtain ⟨G,g,b⟩ := ih fun j hj => fit j (by omega)
    refine ⟨A,a,(tri A G).trans ?_⟩
    have step := two_axes P (n := 2^k) (by positivity) G A (E := E)
      (by push_cast; exact g) (by rw [← pow_succ']; push_cast; exact a)
    rw [pow_succ]
    linarith only [step,b]

end Orient.Rec.Fibre.Mesh
