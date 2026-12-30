import Orient.Vib.Mod.Cut

/-! Homogeneity of the two inverse powers in (A.2). The compact parameter
consists of a direction and two coefficients, even for unbounded offsets. -/
noncomputable section
open LJ Real Set Metric Orient.Concrete
namespace Orient.Vib.Mod

abbrev Param := Plane × ℝ × ℝ

def parameters (w : Window) (l : ℝ) : Set Param :=
  sphere 0 1 ×ˢ (Icc 0 (l^(6-w.m)) ×ˢ Icc 0 (l^(6-w.n)))

def param (w : Window) (z : Plane) : Param :=
  (‖z‖⁻¹ • z, ‖z‖^(6-w.m), ‖z‖^(6-w.n))

def profile (w : Window) (p : Param) (u : Plane) :=
  (w.n * p.2.1 * ‖p.1+u‖^(-w.m) - w.m * p.2.2 * ‖p.1+u‖^(-w.n))/(w.m-w.n)

variable {w : Window} {l : ℝ} {z : Plane} {p : Param}

lemma compact_parameters (w : Window) (l : ℝ) : IsCompact (parameters w l) :=
  (isCompact_sphere _ _).prod (isCompact_Icc.prod isCompact_Icc)

lemma in_parameters (w : Window) (hl : 0 < l) (hz : l ≤ ‖z‖) :
    param w z ∈ parameters w l := by
  have h := norm_pos_iff.mp (hl.trans_le hz)
  refine ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm h),⟨by dsimp [param]; positivity,
    Real.rpow_le_rpow_of_nonpos hl hz ?_⟩,⟨by dsimp [param]; positivity,
      Real.rpow_le_rpow_of_nonpos hl hz ?_⟩⟩ <;> linarith [w.hn,w.hm]

lemma profile_smooth (w : Window) (hp : ‖p.1‖ = 1) :
    ContDiffAt ℝ 2 (Function.uncurry (profile w)) (p,0) := by
  have h : p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  have a : ContDiffAt ℝ 2 (fun x : Param × Plane => ‖x.1.1+x.2‖) (p,0) :=
    (contDiffAt_fst.fst.add contDiffAt_snd).norm ℝ (by simpa using h)
  have e : ‖p.1+(0:Plane)‖ ≠ 0 := by simp [hp]
  exact (((contDiffAt_const.mul contDiffAt_fst.snd.fst).mul (a.rpow_const_of_ne e)).sub
    ((contDiffAt_const.mul contDiffAt_fst.snd.snd).mul (a.rpow_const_of_ne e))).div_const _

lemma profile_at (w : Window) (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (profile w (param w z)) 0 :=
  (profile_smooth w (p := param w z) (norm_smul_inv_norm hz)).comp (0:Plane)
    (f := fun u => (param w z,u)) (contDiffAt_const.prodMk contDiffAt_id)

lemma profile_eq (w : Window) (hz : z ≠ 0) (q : Plane) :
    Gen.V w.m w.n ‖z+q‖ = (‖z‖^6)⁻¹ * profile w (param w z) (‖z‖⁻¹ • q) := by
  have h := norm_pos_iff.mpr hz
  have e (b : ℝ) : ‖z+q‖^(-b) =
      (‖z‖^6)⁻¹*(‖z‖^(6-b)*‖‖z‖⁻¹ • z+‖z‖⁻¹ • q‖^(-b)) := by
    rw [← smul_add,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow h.le,
      show 6-b = ((6:ℕ):ℝ)+ -b by push_cast; ring,Real.rpow_add h,Real.rpow_natCast]
    have t : 0 < ‖z‖^(-b) := by positivity
    field_simp
  rw [Gen.V,e w.m,e w.n]
  unfold profile param
  dsimp only
  ring

lemma profile_line (w : Window) (hz : z ≠ 0) (q : Plane) :
    Line (fun t : ℝ => Gen.V w.m w.n ‖z+t • q‖)
      ((‖z‖^6)⁻¹ * fderiv ℝ (profile w (param w z)) 0 (‖z‖⁻¹ • q))
      ((‖z‖^6)⁻¹ * D₂ (profile w (param w z)) 0 (‖z‖⁻¹ • q) (‖z‖⁻¹ • q)) := by
  apply ((Line.along (profile_at w hz) (‖z‖⁻¹ • q)).scale _).congr
  exact .of_forall fun t => by dsimp only; rw [profile_eq w hz,zero_add,smul_comm]

variable {a : Params}

lemma pair_eq (hz : z ≠ 0) (hb : 0 < a.β) (ht : 0 < a.pairTol) (q : Plane) :
    pair a z q = a.β * (‖z‖^6)⁻¹ * capped (profile a.w (param a.w z))
      a.pairTol ((√a.β)⁻¹ • ‖z‖⁻¹ • q) := by
  let h := (√a.β)⁻¹
  let y := ‖z‖⁻¹ • q
  let F := profile a.w (param a.w z)
  have hs := sqrt_pos.mpr hb
  have hn := norm_pos_iff.mpr hz
  have u : a.β*h^2 = 1 := by
    unfold h
    rw [inv_pow,Real.sq_sqrt hb.le,mul_inv_cancel₀ hb.ne']
  have c : cap (a.pairTol*√a.β*‖z‖) ‖q‖ = cap a.pairTol ‖h • y‖ := by
    rw [bump_scale (by positivity),bump_scale ht]
    simp only [h,y,smul_smul,mul_inv,← mul_assoc]
  have s : quad (D₂ F 0) (h • y) = h^2 * quad (D₂ F 0) y := by
    simp only [quad,map_smul,smul_apply,smul_eq_mul]; ring
  have e := profile_line a.w hz q
  simp only [pair,e.first.deriv,e.second.deriv]
  rw [c,profile_eq a.w hz,profile_eq a.w hz,smul_comm ‖z‖⁻¹ (√a.β)⁻¹,zero_smul,smul_zero]
  change _ = _ * capped F a.pairTol (h • y)
  rw [capped,residual,s,map_smul (fderiv ℝ F 0) h y,smul_eq_mul]
  change (‖z‖^6)⁻¹ * D₂ F 0 y y / 2 + cap _ ‖h • y‖ *
    (a.β*((‖z‖^6)⁻¹ * F (h • y) - (‖z‖^6)⁻¹ * F 0 - h*((‖z‖^6)⁻¹*fderiv ℝ F 0 y)) -
      (‖z‖^6)⁻¹ * D₂ F 0 y y / 2) = _
  unfold quad
  linear_combination (‖z‖^6)⁻¹ * (D₂ F 0 y y / 2) * (cap a.pairTol ‖h • y‖ - 1) * u

end Orient.Vib.Mod
