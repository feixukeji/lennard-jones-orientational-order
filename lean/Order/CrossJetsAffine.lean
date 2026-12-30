import Order.JetComposition
import LJLocal.Packing

/-! Coordinate bounds for displaced planar points. The offset and the
point can be large separately; only their sum at the identity is bounded. -/
noncomputable section
open LJ Filter Topology
open scoped Classical
namespace Orient.Swap.Jet

theorem constant_jets (X : Cloud) (k : ℕ) (c : ℝ) : Bound X k (fun _ => c) |c| := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [Bound]
    refine ⟨le_rfl, fun _ _ => .of_forall fun _ => differentiableAt_const _, fun o _ => ?_⟩
    exact ((zero_bound X k).weaken (abs_nonneg c)).congr (.of_forall fun _ => by simp [diff])

theorem affine_coordinate_jets {R : ℝ} {d : ℕ} (hr : 1 ≤ R) (X : Cloud)
    (A x : Plane) (h : ‖A+x‖ ≤ R^d) (i : Fin 2) :
    polynomialArg X R d (fun u => (A+u x) i) := by
  have slope (o : Dir) : ∃ c : ℝ, |c| ≤ 1 ∧ ∀ u : Map,
      HasDerivAt (fun t => (A+line u o t x) i) c 0 := by
    by_cases e : x = o.1
    · let v : Plane := EuclideanSpace.single o.2 (1:ℝ)
      have unit : ‖v‖ = 1 := by simp [v]
      refine ⟨v i, (PiLp.norm_apply_le v i).trans_eq unit, fun u => ?_⟩
      have eq : (fun t => (A+line u o t x) i) = fun t => (A+u x) i + t * v i := by
        funext t
        simp only [e, line, Function.update_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          add_assoc, v]
      rw [eq]
      simpa only [one_mul] using
        ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add ((A+u x) i)
    refine ⟨0, by norm_num, fun u => ?_⟩
    simp only [line, Function.update_of_ne e]
    exact hasDerivAt_const _ _
  have cont : Continuous fun u : Map => A+u x := continuous_const.add (continuous_apply x)
  refine ⟨((PiLp.continuous_apply 2 _ i).comp cont).continuousAt, ?_⟩
  rw [Bound]
  refine ⟨(PiLp.norm_apply_le (A+x) i).trans h, ?_, ?_⟩
  · intro o _
    obtain ⟨_, _, rule⟩ := slope o
    exact .of_forall fun u => (rule u).differentiableAt
  intro o _
  obtain ⟨c, hc, rule⟩ := slope o
  exact ((constant_jets X 7 c).weaken (hc.trans (one_le_pow₀ hr))).congr
    (.of_forall fun u => (rule u).deriv.symm)

theorem plane_norm_sq_jets {X : Cloud} {R : ℝ} {d : ℕ} {G : Map → Plane}
    (hr : 512 ≤ R) (cont : ContinuousAt G id)
    (coord : ∀ i, Bound X 8 (fun u => G u i) (R^d)) :
    polynomialArg X R (d+d+1) (fun u => ‖G u‖^2) := by
  have sq (i) := (coord i).mul (coord i)
  refine ⟨cont.norm.pow 2, (((sq 0).add (sq 1)).weaken ?_).congr ?_⟩
  · have rp : 0 < R := by linarith
    rw [pow_succ R (d+d), pow_add]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ R^d*R^d))
  exact .of_forall fun u => by simpa only [pow_two] using (LJ.Local.norm_sq_coord (G u)).symm

theorem affine_sq_jets {R : ℝ} {d : ℕ} (hr : 512 ≤ R) (X : Cloud)
    (A x : Plane) (h : ‖A+x‖ ≤ R^d) :
    polynomialArg X R (d+d+1) (fun u => ‖A+u x‖^2) := by
  have cont : Continuous fun u : Map => A+u x := continuous_const.add (continuous_apply x)
  exact plane_norm_sq_jets hr cont.continuousAt
    fun i => (affine_coordinate_jets (by linarith) X A x h i).2

theorem affine_norm_jets (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (X : Cloud) (A x : Plane),
      (R^d)⁻¹ ≤ ‖A+x‖ → ‖A+x‖ ≤ R^d → polynomialArg X R D (fun u => ‖A+u x‖) := by
  obtain ⟨D, root⟩ := root_jets (d+d+1)
  refine ⟨D, ?_⟩
  filter_upwards [root, eventually_ge_atTop (512:ℝ)] with R sqrt hr
  intro X A x lo hi
  have r : 1 ≤ R := by linarith
  have low : (R^(d+d+1))⁻¹ ≤ ‖A+x‖^2 := by
    calc
      _ ≤ (R^(d+d))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ r (Nat.le_succ _))
      _ = ((R^d)⁻¹)^2 := by rw [pow_add, mul_inv, pow_two]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) lo 2
  have h := sqrt X _ (affine_sq_jets hr X A x hi) low
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h

theorem polynomialArg.sub_div {X : Cloud} {R b c : ℝ} {d e : ℕ} {g : Fun}
    (h : polynomialArg X R d g) (hr : 512 ≤ R) (hb : |b| ≤ R^d) (hc : |c⁻¹| ≤ R^e) :
    polynomialArg X R (d+e+1) (fun u => (g u-b)/c) := by
  simp only [sub_eq_add_neg, div_eq_mul_inv]
  have rp : 0 < R := by linarith
  refine ⟨(h.1.add continuousAt_const).mul continuousAt_const, ?_⟩
  have add := h.2.add ((constant_jets X 8 b).weaken hb).neg
  refine (add.mul ((constant_jets X 8 c⁻¹).weaken hc)).weaken ?_
  rw [pow_succ R (d+e), pow_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ R^d*R^e))

end Orient.Swap.Jet
