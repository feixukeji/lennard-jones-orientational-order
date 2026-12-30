import Order.PatchMark

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib
open Concrete Orient.Vib.Mod
open Filter Topology

private lemma mixed_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) (a b : E) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => F (x + s • a + t • b)) 0) 0 = D₂ F x a b := by
  have zero : x + (0 : ℝ) • a = x := by simp
  have near := (Line.affine x a 0).continuousAt
  rw [ContinuousAt, zero] at near
  have eq : (fun s : ℝ => deriv (fun t : ℝ => F (x + s • a + t • b)) 0) =ᶠ[𝓝 0]
      fun s => fderiv ℝ F (x + s • a) b := by
    filter_upwards [near.eventually (hF.eventually (by simp))] with s hs
    exact (Line.along hs b).first.deriv
  have d := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have along := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Line.affine x a 0) zero.symm
  have eval := along.clm_apply (hasDerivAt_const (0 : ℝ) b)
  simp only [map_zero, add_zero] at eval
  exact (eval.congr_of_eventuallyEq eq).deriv

theorem listed_line {η L : ℝ} {U : Correction} {S : Finset Lattice}
    {z : Patch} (h : Regular η L U) (sep : Apart η z S) (v : Patch) :
    Line (fun t : ℝ => listed U (z+t • v) S)
      (∑ i ∈ S, ∑ d, v i d * firstAt U z S i d)
      (∑ i ∈ S, ∑ d, ∑ j ∈ S, ∑ b, v i d * v j b * secondAt U z S i d j b) := by
  let restrict (w : Patch) := fun i : S => w i.val
  let extend (X : S → Plane) : Patch := fun i => if hi : i ∈ S then X ⟨i, hi⟩ else 0
  let F (X : S → Plane) := listed U (extend X) S
  have read (w : Patch) (i : Lattice) (hi : i ∈ S) : extend (restrict w) i = w i := by
    simp [extend, restrict, hi]
  have eq (w : Patch) : listed U w S = F (restrict w) := by
    unfold F listed
    exact congrArg (U none) (image_congr fun i hi => Prod.ext (read w i hi).symm rfl)
  have smooth : ContDiffAt ℝ 6 F (restrict z) := by
    refine listed_smooth (z := extend) h ?_ ?_
    · intro i hi j hj ne
      rw [read z i hi, read z j hj]
      exact sep i hi j hj ne
    · intro i hi
      simp only [extend, dite_eq_left hi]
      exact (contDiff_apply ℝ Plane (⟨i, hi⟩ : S)).contDiffAt
  have hF : ContDiffAt ℝ 2 F (restrict z) := smooth.of_le (by norm_num)
  let dir (i : Lattice) (d : Fin 2) : S → Plane :=
    fun j => if j.val = i then EuclideanSpace.single d 1 else 0
  have move (w : Patch) (i : Lattice) (d : Fin 2) (t : ℝ) :
      restrict (vary w i d t) = restrict w + t • dir i d := by
    funext j
    by_cases hj : j.val = i <;> simp [restrict, vary, dir, hj]
  have first (i d) : firstAt U z S i d = fderiv ℝ F (restrict z) (dir i d) := by
    change deriv (fun t => listed U (vary z i d t) S) 0 = _
    simp_rw [eq, move]
    exact (Line.along hF (dir i d)).first.deriv
  have second (i d j b) : secondAt U z S i d j b = D₂ F (restrict z) (dir i d) (dir j b) := by
    change deriv (fun s => deriv (fun t => listed U (vary (vary z i d s) j b t) S) 0) 0 = _
    simp_rw [eq, move]
    exact mixed_along hF (dir i d) (dir j b)
  have decomp : restrict v = ∑ i ∈ S, ∑ d : Fin 2, v i d • dir i d := by
    funext j
    rw [Finset.sum_apply, sum_eq_single_of_mem j.val j.property]
    · ext k
      fin_cases k <;> simp [restrict, dir, Finset.sum_apply, Fin.sum_univ_two, EuclideanSpace.single]
    · intro i _ ne
      simp [Finset.sum_apply, dir, ne.symm]
  have expand (A : (S → Plane) →L[ℝ] ℝ) :
      A (restrict v) = ∑ i ∈ S, ∑ d : Fin 2, v i d * A (dir i d) := by
    rw [decomp]
    simp only [map_sum, map_smul, smul_eq_mul]
  have path : (fun t : ℝ => listed U (z + t • v) S) =
      fun t : ℝ => F (restrict z + t • restrict v) := funext fun t => eq (z + t • v)
  rw [path]
  convert Line.along hF (restrict v) using 1
  · rw [expand]
    simp only [first]
  · change _ = (D₂ F (restrict z)).flip (restrict v) (restrict v)
    rw [expand]
    simp only [ContinuousLinearMap.flip_apply, expand, second, mul_sum, mul_assoc]

end Orient.Vib
