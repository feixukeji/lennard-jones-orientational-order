import Orient.Swap.Loc.Symmetry

/-! Physical and displacement-coordinate arguments agree test by test. -/
noncomputable section
open LJ LJ.Local Orient.Concrete
namespace Orient.Swap

variable {a : Params} {j s : ℕ} {t : Patch → Plane × Plane}

def both (Q : Plane ≃ₗᵢ[ℝ] Plane) : (Plane × Plane) →ₗ[ℝ] (Plane × Plane) :=
  (Q.toLinearEquiv.toLinearMap).prodMap Q.toLinearEquiv.toLinearMap

lemma both_frob (Q : Plane ≃ₗᵢ[ℝ] Plane) (M : Plane × Plane) : frob (both Q M) = frob M := by
  change frob (Q M.1,Q M.2) = _
  simp [frob]

lemma both_columns (Q : Plane ≃ₗᵢ[ℝ] Plane) (x y : Plane) :
    columns (Q x) (Q y) = both Q (columns x y) := by
  change columns (Q x) (Q y) = (Q (columns x y).1,Q (columns x y).2)
  simp only [columns,map_smul,map_sub]

lemma both_grad (Q : Plane ≃ₗᵢ[ℝ] Plane) (F : Patch) (s : ℕ) (v : Lattice) :
    grad (Q ∘ F) s v = both Q (grad F s v) := by
  have c (w : Lattice) : Concrete.cell (Q ∘ F) w = both Q (Concrete.cell F w) := by
    simp only [Concrete.cell,Function.comp_apply,← map_sub,← map_add,both_columns,map_smul]
  simp only [grad,c,map_smul,map_sum]

lemma both_test (Q : Plane ≃ₗᵢ[ℝ] Plane) (F : Patch) (ht : t ∈ tests s) :
    t (Q ∘ F) = both Q (t F) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
  rcases List.mem_append.mp hb with hd|hd
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
    simp only [Function.comp_assoc,both_grad,map_sub]
  split at hd
  · rw [List.mem_singleton] at hd
    subst t
    dsimp only
    rw [map_sub]
    simp only [Function.comp_apply,← map_sub,both_columns]
  contradiction

theorem scaled_physical (l : ℝ) (p : Period) (ν : Channel) (F : Patch) (v : Lattice) (k : ℕ) :
    scaled a F v k = (lengths (physical a j l p ν F) v k).map
      (fun y => Real.sqrt (2^k)*y/a.b) := by
  let Q := rotP (angle (a.R j) p ν)
  let T := fun u => motion (a.R j) l p ν (v+u)
  let Y := fun u => F (v+u)
  let c := (Real.sqrt a.β)⁻¹
  have e : (fun u => physical a j l p ν F (v+u)) = c • (Q ∘ Y) + T := by
    ext1 u
    exact add_comm _ _
  simp only [scaled,lengths,List.map_map,e]
  refine List.map_congr_left fun t ht => ?_
  dsimp only [Function.comp_apply]
  rw [test_linear ht,test_constant ht (by positivity) (motion_constant _ _ _ _ _),add_zero,
    both_test Q Y ht,frob_smul,both_frob,abs_of_nonneg (by unfold c; positivity)]
  unfold c Y
  ring

end Orient.Swap
