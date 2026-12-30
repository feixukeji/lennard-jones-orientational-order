import Orient.Swap.Loc.Transition
import Orient.Swap.Loc.Survival

/-! Wall feasibility on the entire perturbed refill in its lattice chart,
through the last retained root. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {j k : ℕ} {v : Lattice} {X Y T : Patch}

lemma test_split {s : ℕ} {t : Patch → Plane × Plane} (ht : t ∈ tests s) (hs : 0 < s)
    (h : ConstantDiff T) (c : ℝ) :
    t Y = c • t X + t (fun u => Y u-(T u+c • (X u-T u))) := by
  let E := fun u => Y u-(T u+c • (X u-T u))
  have e : Y = c • X + ((1-c) • T + E) := by
    ext1 u
    simp only [Pi.add_apply,Pi.smul_apply,E]
    module
  calc
    _ = t (c • X + ((1-c) • T + E)) := congrArg t e
    _ = c • t X + t E := by rw [test_linear ht,test_linear ht,test_constant ht hs h,
      smul_zero,zero_add]

lemma margin_arithmetic {R x : ℝ} (hr : 2 ≤ R) (hx : 0 ≤ x) :
    (1-x)*(1-1/R)+(x+1/R)/4 ≤ 1-1/(4*R) := by
  have r : 0 < R := by linarith
  field_simp
  nlinarith

def ChartRoom (a : Params) (j : ℕ) (Y : Patch) :=
  ∀ v, 4*rad v ≤ 21*a.R j → ∀ k ≤ a.topBit j, ∀ x ∈ lengths Y v k,
    Real.sqrt (2^k)*x/a.b ≤ 1-1/(4*a.R j)

theorem refill_room (rs : RefillScale a) (n : Numeric a) (valid : a.Valid)
    (ts : TestScale a) (sc : TaperScale a) {l : ℝ} {p : Period} {ν : Channel}
    (reg : regularity a j X (motion (a.R j) l p ν) ≠ 0)
    (pert : ∀ w, rad w ≤ 5*a.R j+a.R j/2 →
      ‖Y w - fillPatch (a.R j) (motion (a.R j) l p ν) X w‖ ≤ 1/(a.R j:ℝ)^2) :
    ChartRoom a j Y := by
  intro v hi k hk x hx
  let R := a.R j
  let T := motion R l p ν
  let shift := fun F : Patch => fun u => F (v+u)
  let c := taper R v
  let E := fun u => Y (v+u)-(T (v+u)+c • (X (v+u)-T (v+u)))
  let D := 10000*osc R (2^k) v
  have b := valid.2.2.2.2.2.2.2.1
  have big : (2:ℝ) ≤ R := (by norm_num : (2:ℝ) ≤ 10^10).trans (rs.large.trans (radius_ge n j))
  have hr : 0 < (R:ℝ) := by linarith
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ (depth_bounds ..).1 (depth_bounds ..).2)
  have hs : 0 < 2^k := pow_pos (by decide : 0 < 2) k
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (le_trans (by positivity)
    (osc_lower (root8_large rs n) hs v))
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have le : frob (t E) ≤ 16*D/((2^k:ℕ):ℝ) :=
    contrast_le hs hD (fun _ hu => transition_error rs n ts reg hi hk pert hu) ht
  have bound : frob (t (shift Y)) ≤ c * frob (t (shift X)) + 16*D/((2^k:ℕ):ℝ) := by
    have eq : t (shift Y) = c • t (shift X) + t E :=
      test_split (Y := shift Y) (X := shift X) ht hs (motion_constant R l p ν v) c
    rw [eq]
    refine (frob_add _ _).trans (add_le_add ?_ le)
    rw [frob_smul,abs_of_nonneg hc]
  have main : c * (Real.sqrt (2^k)*frob (t (shift X))/a.b) ≤ c*(1-1/R) := by
    by_cases low : 2*a.R j ≤ rad v
    · exact mul_le_mul_of_nonneg_left (old_wall hr reg low (by omega) hk _
        (List.mem_map.mpr ⟨t,ht,rfl⟩)) hc
    have off : c = 0 := taper_zero (Nat.cast_pos.mp hr) (by unfold R; omega)
    rw [off,zero_mul,zero_mul]
  have extra := normalized_osc rs n sc b hk v
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _))
    b.le).trans ?_
  calc
    _ = c*(Real.sqrt (2^k)*frob (t (shift X))/a.b) +
        Real.sqrt (2^k)*(16*D/((2^k:ℕ):ℝ))/a.b := by ring
    _ ≤ c*(1-1/R) + slack R v/4 := add_le_add main extra
    _ ≤ _ := margin_arithmetic big (show 0 ≤ depth R v^8 by positivity)

end Orient.Swap
