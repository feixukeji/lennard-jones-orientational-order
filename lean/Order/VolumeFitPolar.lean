import Order.VolumeFitAxes

/-! Frobenius cost in triangular coordinates. Exchanging the two lattice
axes is an orthogonal reflection of the Cartesian domain of the fit. -/
noncomputable section
open LJ LJ.Local Real
open scoped Classical
namespace Orient.Evo.Volume.Fit
open Concrete Swap.Jet.OldTest

variable {a : Params} {j : ℕ} {p q : Period} {ν μ : Channel} {l : ℝ}
  {e : Plane ≃ᵢ Plane} {b : Bool}

private lemma frob_swap (x y : Plane) : frob (columns y x) = frob (columns x y) := by
  unfold frob columns
  apply congrArg Real.sqrt
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),norm_sq_coord,PiLp.sub_apply,
    PiLp.smul_apply,smul_eq_mul]
  ring

private lemma frob_map (Q : Plane ≃ₗᵢ[ℝ] Plane) (x y : Plane) :
    frob (columns (Q x) (Q y)) = frob (columns x y) := by
  simp only [frob,columns,← map_smul,← map_sub,Q.norm_map]

private lemma basis (l θ : ℝ) :
    Rec.basisFit l θ = columns (rotP θ (triPoint l (1,0))) (rotP θ (triPoint l (0,1))) := by
  have root : √3 ≠ 0 := by positivity
  have e : (2:ℝ) • triPoint l (0,1) - triPoint l (1,0) = √3 • (!₂[0,l] : Plane) := by
    apply plane_ext <;> simp [triPoint] <;> ring
  apply Prod.ext
  · exact congrArg (rotP θ) (by apply plane_ext <;> simp [triPoint])
  simp only [Rec.basisFit,columns,← map_smul,← map_sub,e,inv_smul_smul₀ root]

private def slope (R : ℕ) (p : Period) (ν : Channel) (v : Lattice) :=
  (2*((21*R/4 : ℕ):ℝ))⁻¹ • (Concrete.block R p ν v - Concrete.block R p ν (-v))

private def residual (R : ℕ) (p : Period) (ν : Channel) (l θ : ℝ) (v : Lattice) :=
  slope R p ν v - rotP θ (triPoint l v)

private lemma cost_columns (R : ℕ) (p : Period) (ν : Channel) (l θ : ℝ) :
    matrix R p ν - Rec.basisFit l θ =
      columns (residual R p ν l θ (1,0)) (residual R p ν l θ (0,1)) := by
  have sub (x y u v : Plane) : columns x y - columns u v = columns (x-u) (y-v) := by
    apply Prod.ext
    · rfl
    simp only [columns,Prod.snd_sub]
    module
  rw [basis,matrix,← Swap.columns_smul,sub]
  simp only [residual,slope,Prod.neg_mk,neg_zero]

private lemma cost_flip (X : Patch) (b : Bool) :
    frob (columns (X (1,0)) (X (0,1))) =
      frob (columns (X (axis b (1,0))) (X (axis b (0,1)))) := by
  cases b
  · rfl
  exact frob_swap _ _

lemma cost_image (h : handed e b) (hr : 1000 ≤ a.R j)
    (m : fitMatch a j p q ν μ e b) (l θ : ℝ) :
    let R := a.R j
    ∃ φ, frob (matrix R q μ - Rec.basisFit l φ) = frob (matrix R p ν - Rec.basisFit l θ) ∧
      ∀ v, rotP φ (triPoint l (axis b v)) = e.toRealLinearIsometryEquiv (rotP θ (triPoint l v)) := by
  intro R
  obtain ⟨φ,rot⟩ := rotation h θ
  let Q := e.toRealLinearIsometryEquiv
  have image (v : Lattice) (hv : v ∈ Rec.fitDirs) (hn : -v ∈ Rec.fitDirs) :
      residual R q μ l φ (axis b v) = Q (residual R p ν l θ v) := by
    have neg : -(axis b v) = axis b (-v) := by cases b <;> rfl
    unfold residual slope R
    rw [neg,block_eq hr m v hv,block_eq hr m (-v) hn,rot,map_sub,map_smul,diff]
  refine ⟨φ,?_,rot l⟩
  rw [cost_columns,cost_columns]
  rw [cost_flip (residual R q μ l φ) b,image (1,0) (by decide) (by decide),
    image (0,1) (by decide) (by decide),frob_map]

lemma minimum_le (h : handed e b) (hr : 1000 ≤ a.R j) (hl : 0 < l)
    (m : fitMatch a j p q ν μ e b) :
    let R := a.R j
    frob (matrix R q μ - Rec.basisFit l (angle R q μ)) ≤
      frob (matrix R p ν - Rec.basisFit l (angle R p ν)) := by
  intro R
  obtain ⟨φ,eq,_⟩ := cost_image h hr m l (angle R p ν)
  exact (Rec.closest_polar hl.le (matrix R q μ) φ).trans_eq eq

private lemma cost_sq (F : Plane × Plane) (l θ : ℝ) :
    frob (F - Rec.basisFit l θ)^2 =
      ‖F.1‖^2 + ‖F.2‖^2 + 2*l^2 - 2*l*(‖polar F‖*cos ((polar F).arg-θ)) := by
  have proj : (polar F).re*cos θ + (polar F).im*sin θ =
      ‖polar F‖*cos ((polar F).arg-θ) := by
    rw [← Complex.norm_mul_cos_arg (polar F),← Complex.norm_mul_sin_arg (polar F),cos_sub]
    ring
  rw [frob,Real.sq_sqrt (by positivity),← proj]
  simp [Rec.basisFit,polar,norm_sq_coord,rotP_apply0,rotP_apply1]
  linear_combination 2*l^2 * Real.sin_sq_add_cos_sq θ

private lemma nondegenerate {F : Plane × Plane} (hl : 0 < l) (on' : fitCap l F ≠ 0) :
    0 < ‖polar F‖ := by
  have bound : frob (F-Rec.basisFit l (polar F).arg) ≤ 2*(l/100) :=
    Swap.cap_support (by positivity) on'
  have sq := pow_le_pow_left₀ (show 0 ≤ frob (F-Rec.basisFit l (polar F).arg) from sqrt_nonneg _) bound 2
  rw [cost_sq,sub_self,cos_zero,mul_one] at sq
  by_contra! bad
  nlinarith only [sq,mul_nonpos_of_nonneg_of_nonpos hl.le bad,sq_nonneg ‖F.1‖,
    sq_nonneg ‖F.2‖,sq_pos_of_pos hl]

lemma unique_rotation {F : Plane × Plane} {φ : ℝ} (hl : 0 < l) (on' : fitCap l F ≠ 0)
    (eq : frob (F-Rec.basisFit l (polar F).arg) = frob (F-Rec.basisFit l φ)) :
    ∀ u, rotP (polar F).arg u = rotP φ u := by
  have pos := nondegenerate hl on'
  have sq := congrArg (fun x : ℝ => x^2) eq
  rw [cost_sq,cost_sq,sub_self,cos_zero,sub_right_inj] at sq
  have one := mul_left_cancel₀ pos.ne' (mul_left_cancel₀ (by positivity : 2*l ≠ 0) sq)
  let θ := (polar F).arg
  have dot : 1 = cos θ*cos φ + sin θ*sin φ := by rwa [cos_sub] at one
  have zero : (cos θ-cos φ)^2+(sin θ-sin φ)^2 = 0 := by
    linear_combination Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq φ + 2*dot
  have hc : cos θ = cos φ := by nlinarith [sq_nonneg (sin θ-sin φ)]
  have hs : sin θ = sin φ := by nlinarith [sq_nonneg (cos θ-cos φ)]
  intro u
  change rotP θ u = _
  apply plane_ext <;> simp only [rotP_apply0,rotP_apply1,hc,hs]

end Orient.Evo.Volume.Fit
