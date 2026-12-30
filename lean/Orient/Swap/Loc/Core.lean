import Orient.Swap.Loc.Separation

/-! Exclusion of unordered core particles by the two lattice coordinates. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

def latticeCoord (i : Bool) (v : Lattice) := if i then v.1 else v.2

def projection (θ : ℝ) (i : Bool) : Plane →ₗ[ℝ] ℝ :=
  let Q := (rotP θ).symm
  { toFun := fun y => if i then Q y 0-Q y 1/Real.sqrt 3 else 2*Q y 1/Real.sqrt 3
    map_add' := by intro x y; simp only [map_add,PiLp.add_apply]; split <;> ring
    map_smul' := by
      intro c x
      simp only [map_smul,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
      split <;> ring }

lemma projection_le (θ : ℝ) (i : Bool) (y : Plane) :
    |projection θ i y| ≤ 2*‖y‖ := by
  let z := (rotP θ).symm y
  have t : 1 ≤ Real.sqrt 3 := by norm_num
  have b (j : Fin 2) : |z j| ≤ ‖y‖ := (PiLp.norm_apply_le _ _).trans_eq
    ((rotP θ).symm.norm_map y)
  have u : |z 1/Real.sqrt 3| ≤ ‖y‖ := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) t).trans (b 1)
  cases i
  · change |2*z 1/Real.sqrt 3| ≤ _
    rw [mul_div_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  change |z 0-z 1/Real.sqrt 3| ≤ _
  exact (abs_sub _ _).trans (by linarith [b 0])

lemma strip_convex (L : Plane →ₗ[ℝ] ℝ) (t : Plane) (r : ℝ) :
    Convex ℝ {y | |L (y-t)| ≤ r} := by
  intro x hx y hy a b ha hb hab
  change |L (x-t)| ≤ r at hx
  change |L (y-t)| ≤ r at hy
  have e : a • x + b • y - t = a • (x-t)+b • (y-t) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  simp only [mem_ofPred_eq,e,map_add,map_smul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {e : Seam}
  {v : Lattice} {l : ℝ} {x : Plane}

lemma projection_error (i : Bool)
    (near : ‖x-motion (a.R j) l p ν v‖ ≤ smallDisp (a.R j) l) :
    |projection (angle (a.R j) p ν) i (x-centre (a.R j) p ν) - l*latticeCoord i v| ≤
      2*smallDisp (a.R j) l := by
  let t := centre (a.R j) p ν
  let θ := angle (a.R j) p ν
  have exact' : projection θ i (rotP θ (triPoint l v)) = l*latticeCoord i v := by
    have hp : 0 < Real.sqrt 3 := by positivity
    cases i <;> simp [projection,latticeCoord,triPoint] <;> field_simp
    ring
  change |projection θ i (x-t) - l*latticeCoord i v| ≤ _
  rw [← exact',← map_sub,← sub_add_eq_sub_sub]
  exact (projection_le ..).trans (mul_le_mul_of_nonneg_left near (by norm_num))

lemma core_range (s : BandSize a j ((run a U).spacing j)) (c : a.Cold)
    (he : e ∈ (run a U).seams j p ν) (hx : inside (a.R j) (seamField (run a U) j p ν e) x) :
    ‖x-centre (a.R j) p ν‖ ≤ 88*((run a U).spacing j*a.R j) := by
  have r : 0 < a.R j := by have := s.big; omega
  refine inside_radius r hx fun w hw => seam_range s c he ?_
  have := boundary_iff.mp hw
  exact in_supplied (by omega) (by omega)

lemma core_far (s : BandSize a j ((run a U).spacing j)) (c : a.Cold)
    (he : e ∈ (run a U).seams j p ν) (hv : deep (a.R j) v)
    (hx : inside (a.R j) (seamField (run a U) j p ν e) x) :
    1.4*(run a U).spacing j ≤ ‖x-seamField (run a U) j p ν e v‖ := by
  let l := (run a U).spacing j
  let t := centre (a.R j) p ν
  let θ := angle (a.R j) p ν
  let Y := seamField (run a U) j p ν e
  let E := smallDisp (a.R j) l
  have lp : 0 < l := s.pos
  have r : 0 < a.R j := by have := s.big; omega
  obtain ⟨i,hi⟩ : ∃ i, (latticeCoord i v).natAbs = rad v := by
    unfold rad
    rcases max_choice v.1.natAbs v.2.natAbs with h|h
    · exact ⟨true,h.symm⟩
    exact ⟨false,h.symm⟩
  let L := projection θ i
  have bound : |L (x-t)| ≤ l*a.R j+2*E := by
    refine inside_convex r hx (strip_convex L t _) ?_
    intro w hw
    have e := boundary_iff.mp hw
    have near := seam_near s c he (in_supplied (v := w) (by omega) (by omega))
    change |L (Y w-t)| ≤ _
    have b : (latticeCoord i w).natAbs ≤ a.R j := by
      cases i <;> simp [latticeCoord,rad] at e ⊢ <;> omega
    have g : |l*latticeCoord i w| ≤ l*a.R j := by
      rw [abs_mul,abs_of_pos lp,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) lp.le
    have d : |L (Y w-t)-l*latticeCoord i w| ≤ 2*E := projection_error i near
    linarith [(abs_sub_abs_le_abs_sub _ _).trans d]
  have test : |L (Y v-t)-l*latticeCoord i v| ≤ 2*E :=
    projection_error i (seam_near s c he (deep_mem hv r))
  have diff : |L (x-t)-L (Y v-t)| ≤ 2*‖x-Y v‖ := by
    rw [← map_sub,sub_sub_sub_cancel_right]
    exact projection_le ..
  have eq : |l*latticeCoord i v| = l*rad v := by
    rw [abs_mul,abs_of_pos lp,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,hi]
  have low : 11*(a.R j:ℝ) ≤ 8*rad v := by exact_mod_cast hv.1
  have unit : l ≤ E := s.unit
  have sum : l*rad v ≤ l*a.R j + 4*E + 2*‖x-Y v‖ := by
    rw [← eq]
    linarith [abs_sub_abs_le_abs_sub (l*latticeCoord i v) (L (Y v-t)),
      abs_sub_abs_le_abs_sub (L (Y v-t)) (L (x-t)),
      abs_sub_comm (l*latticeCoord i v) (L (Y v-t)),abs_sub_comm (L (Y v-t)) (L (x-t))]
  unfold E smallDisp at unit sum
  change 1.4*l ≤ ‖x-Y v‖
  linarith [mul_le_mul_of_nonneg_left low lp.le]

end Orient.Swap
