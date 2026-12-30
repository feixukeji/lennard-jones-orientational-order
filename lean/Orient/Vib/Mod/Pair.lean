import Orient.Vib.Mod.Normalize

/-! The uniform pair Hessian estimate on the entire displacement space.
The constants are independent of the inverse temperature. -/
noncomputable section
open LJ Set Real Orient.Concrete
namespace Orient.Vib.Mod

def ideal (w : Window) (z v : Plane) :=
  deriv (deriv (fun t : ℝ => Gen.V w.m w.n ‖z+t • v‖)) 0

variable {a : Params} {z : Plane} {l δ : ℝ}

lemma profile_estimate (w : Window) (l : ℝ) :
    ∃ B > 0, ∀ p ∈ parameters w l, ‖D₂ (profile w p) 0‖ ≤ B := by
  have c : ContinuousOn (fun p => ‖D₂ (profile w p) 0‖) (parameters w l) := by
    intro p hp
    have h := profile_smooth w (p := p) (mem_sphere_zero_iff_norm.mp hp.1)
    have b : ContinuousAt (Function.uncurry fun p => D₂ (profile w p)) (p,0) :=
      (partial_smooth (n := 0) (partial_smooth (n := 1) h)).continuousAt
    have m : Continuous (fun T : Plane →L[ℝ] Plane →L[ℝ] ℝ => ‖T‖) :=
      continuous_norm (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)
    exact (m.continuousAt.comp (b.comp (x := p) (f := fun u : Param => (u,0))
      (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  obtain ⟨B,h⟩ := (compact_parameters w l).bddAbove_image c
  exact ⟨max B 1,by positivity,fun _ hp =>
    (h (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩

lemma ideal_bound (w : Window) (hl : 0 < l) :
    ∃ B > 0, ∀ z : Plane, l ≤ ‖z‖ → ∀ v : Plane, |ideal w z v| ≤ B/‖z‖^8*‖v‖^2 := by
  obtain ⟨B,hB,h⟩ := profile_estimate w l
  refine ⟨B,hB,fun z hz v => ?_⟩
  have p := hl.trans_le hz
  rw [ideal,(profile_line w (norm_pos_iff.mp p) v).second.deriv,abs_mul,
    abs_of_pos (by positivity : 0 < (‖z‖^6)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (bilinear_bound _ _ _) (by positivity)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h _ (in_parameters w hl hz)) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  field_simp

lemma rescale (hb : 0 < a.β) (ht : 0 < a.pairTol) (hz : z ≠ 0) (q v : Plane) :
    let F := profile a.w (param a.w z)
    let u := fun y : Plane => (√a.β)⁻¹ • ‖z‖⁻¹ • y
    deriv (deriv (fun t : ℝ => pair a z (q+t • v))) 0 - ideal a.w z v =
      a.β * (‖z‖^6)⁻¹ *
      (deriv (deriv (fun t : ℝ => capped F a.pairTol (u q+t • u v))) 0 -
        D₂ F 0 (u v) (u v)) := by
  intro F u
  have he : (fun t : ℝ => pair a z (q+t • v)) = fun t : ℝ =>
      a.β * (‖z‖^6)⁻¹ * capped F a.pairTol (u q+t • u v) := by
    funext t
    rw [pair_eq hz hb ht,smul_add,smul_add,smul_comm ‖z‖⁻¹ t,smul_comm (√a.β)⁻¹ t]
  rw [he,deriv_const_mul_field',deriv_const_mul_field,ideal,
    (profile_line a.w hz v).second.deriv,mul_sub]
  congr 1
  unfold u F
  simp only [map_smul,smul_apply,smul_eq_mul]
  have hh := sqrt_pos.mpr hb
  field_simp
  rw [Real.sq_sqrt hb.le]

theorem pair_perturbation (w : Window) (hl : 0 < l) (hd : 0 < δ) :
    ∃ r > 0, ∀ a : Params, a.w = w → 0 < a.β → a.pairTol ∈ Ioc 0 r →
      ∀ z : Plane, l ≤ ‖z‖ → ∀ q v : Plane,
        |deriv (deriv (fun t : ℝ => pair a z (q+t • v))) 0 - ideal w z v| ≤
          δ/‖z‖^8*‖v‖^2 := by
  obtain ⟨r,hr,h⟩ := uniform_capped (G := profile w) (compact_parameters w l)
    (fun _ hp => profile_smooth w (mem_sphere_zero_iff_norm.mp hp.1)) hd
  refine ⟨r,hr,?_⟩
  rintro a rfl hb ht z hz q v
  have p := hl.trans_le hz
  have b := sqrt_pos.mpr hb
  rw [rescale hb ht.1 (norm_pos_iff.mp p),abs_mul,abs_of_pos
    (show 0 < a.β*(‖z‖^6)⁻¹ by positivity)]
  refine (mul_le_mul_of_nonneg_left (h _ ht _ (in_parameters _ hl hz) _ _)
    (by positivity)).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  field_simp
  rw [Real.sq_sqrt hb.le]

end Orient.Vib.Mod
