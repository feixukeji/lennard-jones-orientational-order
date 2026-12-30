import Order.ScaleRotation
import Order.FacePaths

/-! One power for the path to the selected endpoint, two for the
multiplicity of a face. This is summable against the fourth power
in the static interaction weights. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Concrete Vib

theorem fit_offsets {ι : Type} [Fintype ι] {C E : ℝ} (rig : DiscreteRigidity C)
    (P : ι → Patch) (B : ι → Rigid.Op) (he : 0 ≤ E) (k : ℕ)
    (centre : ∑ i, ‖face (P i) 0 - B i‖^2 ≤ E)
    (cost : ∀ j ≤ k, C*(∑ i, faceSum (2^j) (P i) strain) ≤ ((2:ℝ)^j)^2*E) :
    ∃ R : ι → ℝ, (∀ i, 0 ≤ R i ∧ ∀ v ∈ Concrete.box (2^k), ‖pt v‖ ≤ (2:ℝ)^k →
        ‖P i v - P i 0 - B i (pt v)‖ ≤ R i) ∧
      (∑ i, (R i)^2) ≤ 208*((2:ℝ)^k)^3*E := by
  obtain ⟨A,fit,change⟩ := fit_scales rig P B he k centre cost
  let n := 2^k
  let X : ℝ := (2:ℝ)^k
  let L (i : ι) := faceSum n (P i) (loss (A i))
  let F (i : ι) := 128*X*L i + 2*X^2*‖A i - B i‖^2
  have xp : 0 < X := by unfold X; positivity
  have pos (i) : 0 ≤ F i := by
    have : 0 ≤ L i := face_nn _ _ _
    unfold F; positivity
  refine ⟨fun i => √(F i),fun i => ⟨sqrt_nonneg _,?_⟩,?_⟩
  · intro v mv size
    apply Real.le_sqrt_of_sq_le
    let U := P i v-P i 0
    have err : ‖U-A i (pt v)‖^2 ≤ 64*X*L i := by
      simpa only [U,X,L,n,Nat.cast_pow,Nat.cast_ofNat] using fit_point (P i) _ (A i) mv
    have step : ‖A i (pt v) - B i (pt v)‖ ≤ ‖A i - B i‖*X :=
      ((A i-B i).le_opNorm (pt v)).trans (mul_le_mul_of_nonneg_left size (norm_nonneg _))
    have d := (norm_sub_le_norm_sub_add_norm_sub U (A i (pt v)) (B i (pt v))).trans
      (add_le_add le_rfl step)
    unfold F
    change ‖U - B i (pt v)‖^2 ≤ _
    linarith only [pow_le_pow_left₀ (norm_nonneg _) d 2,err,
      sq_nonneg (‖U-A i (pt v)‖ - ‖A i-B i‖*X)]
  simp only [Real.sq_sqrt (pos _),F,sum_add_distrib,← mul_sum]
  change (∑ i, L i) ≤ X^2*E at fit
  change (∑ i, ‖A i-B i‖^2) ≤ 20*(2*X-1)*E at change
  change _ ≤ 208*X^3*E
  linarith only [mul_le_mul_of_nonneg_left fit xp.le,
    mul_le_mul_of_nonneg_left change (sq_nonneg X),mul_nonneg (sq_nonneg X) he]

end Orient.Rec.Fibre.Mesh
