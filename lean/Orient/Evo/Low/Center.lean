import Orient.Evo.Crystal

/-! A four-translate tail bound. It works for the lower Lebesgue integral
itself; only the pin, and no part of the interaction, needs measurability. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Low
open Concrete

variable {M R : ℕ}

def center (R : ℕ) (u : Field M) := ((pinSet R M).card:ℝ)⁻¹ • ∑ i ∈ pinSet R M, u i

lemma center_cont (R M : ℕ) : Continuous (@center M R) := by
  unfold center
  fun_prop

private lemma plane_sq (x : Plane) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

private lemma four (x : Plane) (h : 8 ≤ ‖x‖) :
    3 + ‖!₂[(1:ℝ),0]-x‖^2/2 ≤ ‖x‖^2/2 ∨
    3 + ‖!₂[(-1:ℝ),0]-x‖^2/2 ≤ ‖x‖^2/2 ∨
    3 + ‖!₂[(0:ℝ),1]-x‖^2/2 ≤ ‖x‖^2/2 ∨
    3 + ‖!₂[(0:ℝ),-1]-x‖^2/2 ≤ ‖x‖^2/2 := by
  have t : 64 ≤ ‖x‖^2 := by nlinarith
  rw [plane_sq] at t
  simp [plane_sq]
  by_contra! n
  obtain ⟨a,b,c,d⟩ := n
  have w : (x 0)^2 ≤ 16 := by
    have : -4 ≤ x 0 := by linarith
    have : x 0 ≤ 4 := by linarith
    nlinarith
  have : -4 ≤ x 1 := by linarith
  have : x 1 ≤ 4 := by linarith
  nlinarith

def better (R M : ℕ) (x : Plane) :=
  {u : Field M | 3 + ‖x-center R u‖^2/2 ≤ ‖center R u‖^2/2}

private lemma slice (h : (pinSet R M).Nonempty) (x : Plane) (F : Field M → ℝ≥0∞)
    (bound : ∀ u, 3 + pinEnergy R (minus u x) ≤ pinEnergy R u → 8 * F u ≤ F (minus u x)) :
    8 * (∫⁻ u in better R M x, F u) ≤ ∫⁻ u, F u := by
  have ms : MeasurableSet (better R M x) := by
    have := center_cont R M
    apply measurableSet_le <;> fun_prop
  rw [← lintegral_const_mul' _ _ (by norm_num : (8:ℝ≥0∞) ≠ ⊤)]
  refine (setLIntegral_mono' ms (g := fun u => F (minus u x)) ?_).trans
    (setLIntegral_le_lintegral _ _ |>.trans_eq ?_)
  · intro u hu
    apply bound
    rw [pin_minus h]
    exact hu
  exact (measurePreserving_sub_right volume (fun _ => x)).lintegral_comp_emb
    (Homeomorph.subRight _).isClosedEmbedding.measurableEmbedding F

def nearPin (R M : ℕ) := {u : Field M | ‖center R u‖ < 8}

lemma half (h : (pinSet R M).Nonempty) (F : Field M → ℝ≥0∞) (fin : (∫⁻ u, F u) ≠ ⊤)
    (bound : ∀ x u, 3 + pinEnergy R (minus u x) ≤ pinEnergy R u → 8 * F u ≤ F (minus u x)) :
    (∫⁻ u, F u) ≤ 2 * ∫⁻ u, (nearPin R M).indicator F u := by
  have ms : MeasurableSet (nearPin R M) :=
    measurableSet_lt (center_cont R M).norm.measurable measurable_const
  let T := ∫⁻ u, F u
  let A := ∫⁻ u in nearPin R M, F u
  let B := ∫⁻ u in (nearPin R M)ᶜ, F u
  have e : A+B = T := lintegral_add_compl F ms
  have d : 8 * B ≤ T + (T + (T + T)) := by
    let P := better R M
    have sub : (nearPin R M)ᶜ ⊆ P !₂[1,0] ∪ (P !₂[-1,0] ∪ (P !₂[0,1] ∪ P !₂[0,-1])) :=
      fun u hu => four _ (not_lt.mp hu)
    have s := (lintegral_mono_set (f := F) (μ := volume) sub).trans
      ((lintegral_union_le _ _ _).trans (add_le_add le_rfl
        ((lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _)))))
    refine (mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ≥0∞) ≤ 8)).trans ?_
    simp only [mul_add]
    exact add_le_add (slice h _ F (bound _)) (add_le_add (slice h _ F (bound _))
      (add_le_add (slice h _ F (bound _)) (slice h _ F (bound _))))
  have t : B+B ≤ T := by
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num)).mp
    rw [← two_mul,← mul_assoc,show (4:ℝ≥0∞)*2 = 8 by norm_num]
    exact d.trans_eq (by rw [show (4:ℝ≥0∞) = 1+(1+(1+1)) by norm_num]; simp only [add_mul,one_mul])
  have ba : B ≤ A := ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top fin (le_trans le_add_self e.le)) (t.trans_eq e.symm)
  rw [lintegral_indicator ms,two_mul]
  exact e.symm.le.trans (add_le_add le_rfl ba)

lemma grad_const (X : Patch) (x : Plane) (s : ℕ) (v : Lattice) :
    grad (fun w => X w - x) s v = grad X s v := by
  simp only [grad,Concrete.cell,sub_sub_sub_cancel_right]

lemma scaled_const (a : Params) (X : Patch) (x : Plane) (k : ℕ) :
    scaled a (fun w => X w - x) 0 k = scaled a X 0 k := by
  simp only [scaled,lengths,tests,List.map_flatMap,List.map_append,List.map_map,
    Function.comp_def,zero_add,grad_const]
  split <;> simp [sub_sub_sub_cancel_right]

lemma energy_const (a : Params) (U : Correction) (K : ℕ) (l : ℝ) (u : Field M) (x : Plane) :
    convexEnergy a U K l M (minus u x) = convexEnergy a U K l M u := by
  have d (i : Fin M × Fin M) : periodic (minus u x) i = fun v => periodic u i v - x := by
    funext v
    simp only [periodic,Nat.zero_lt_of_lt i.1.isLt,↓reduceDIte,minus]
  simp only [convexEnergy,smoothEnergy,d,minus,scaled_const,sub_sub_sub_cancel_right]

lemma crystal_half {r : Run} {j : ℕ} (hr : 0 < r.a.R j) (f : FreeEnergy r j)
    (en : ∀ u x, r.complete j (r.spacing j) (r.a.M j) (minus u x) =
      r.complete j (r.spacing j) (r.a.M j) u) :
    r.ideal j ≤ 2 * ∫⁻ u, (nearPin (r.a.R j) (r.a.M j)).indicator (crystal r j) u := by
  refine half (pin_nonempty _ hr) (crystal r j) f.2.2.2.2 fun x u hu => ?_
  unfold crystal
  dsimp only
  rw [en]
  split
  · simp
  rw [← show ENNReal.ofReal 8 = 8 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have d : 8 ≤ Real.exp 3 := by
    simpa [show (2:ℝ)^3 = 8 by norm_num] using
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 3).trans_eq
      (Real.exp_nat_mul 1 3).symm
  refine (mul_le_mul_of_nonneg_right d (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Orient.Evo.Low
