import Orient.Observable

/-! A quarter turn about the centre of D₁ negates the sixth bond moment.
The exceptional sides of the half-open square have zero intensity. -/
noncomputable section
open MeasureTheory Filter Set LJ LJ.Local LJ.Exp
open scoped Real ENNReal
namespace Orient

lemma rotate_meas (θ : ℝ) : Measurable (rotate θ) := by
  apply Config.measurable_of_meas
  intro B hB
  have hm := (rotP θ).continuous.measurable hB
  have e (S : Config) : (rotate θ S).meas B = S.meas (rotP θ ⁻¹' B) := by
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hm,
      Config.lintegral_meas,Config.lintegral_meas]
    rw [show (rotate θ S).val = rotP θ '' S.val from rfl,
      ← (Equiv.Set.image (rotP θ) S.val (rotP θ).injective).tsum_eq]
    rfl
  simp_rw [e]
  exact (Measure.measurable_coe hm).comp Config.measurable_meas

private def T (x : Plane) := rotP (π/2) x + !₂[1,0]

private lemma Tx (x : Plane) : T x 0 = 1 - x 1 ∧ T x 1 = x 0 := by
  simp [T,rotP_apply0,rotP_apply1]; ring

private lemma Tinj : Function.Injective T := fun _ _ he =>
  (rotP (π/2)).injective (add_right_cancel he)

private lemma Tsub (x y : Plane) : T x - T y = rotP (π/2) (x-y) := by
  simp [T]

private lemma Tnear (ℓ : ℝ) (x y : Plane) : near ℓ (T x) (T y) ↔ near ℓ x y := by
  simp only [near,ne_eq,Tinj.eq_iff,Tsub,LinearIsometryEquiv.norm_map]

private lemma Tcross (x y : Plane) :
    Local.cross (rotP (π/2) x) (rotP (π/2) y) = Local.cross x y := by
  simp [Local.cross, rotP_apply0, rotP_apply1]; ring

private lemma Tgood (ℓ q : ℝ) (X : Set Plane) (x : Plane) :
    Good ℓ q (T '' X) (T x) ↔ Good ℓ q X x := by
  have test (v : Fin 6 → Plane) :
      (∀ i, err ℓ (T (v i) - T x) ≤ q ∧ err ℓ (T (v (i+1)) - T (v i)) ≤ q ∧
        0 < Local.cross (T (v i) - T x) (T (v (i+1)) - T x)) ↔
      (∀ i, err ℓ (v i - x) ≤ q ∧ err ℓ (v (i+1) - v i) ≤ q ∧
        0 < Local.cross (v i - x) (v (i+1) - x)) := by
          simp only [err,Tsub,Tcross,LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨hx,v,hv,hmem,hall,h⟩
    choose w hw he using fun i => (hmem i).1
    have eq : v = T ∘ w := funext fun i => (he i).symm
    subst v
    refine ⟨Tinj.mem_set_image.mp hx,w,fun i j e => hv (congrArg T e),
      fun i => ⟨hw i,(Tnear _ _ _).mp (hmem i).2⟩,?_, (test w).mp h⟩
    intro y hy h'
    obtain ⟨i,hi⟩ := hall (T y) (mem_image_of_mem T hy) ((Tnear _ _ _).mpr h')
    exact ⟨i,Tinj hi⟩
  · rintro ⟨hx,v,hv,hmem,hall,h⟩
    refine ⟨mem_image_of_mem _ hx,T ∘ v,Tinj.comp hv,
      fun i => ⟨mem_image_of_mem _ (hmem i).1,(Tnear _ _ _).mpr (hmem i).2⟩,?_, (test v).mpr h⟩
    rintro _ ⟨y,hy,rfl⟩ h'
    obtain ⟨i,rfl⟩ := hall y hy ((Tnear _ _ _).mp h')
    exact ⟨i,rfl⟩

private lemma Tbond (x : Plane) : bond (rotP (π/2) x) = -bond x := by
  have e : (⟨rotP (π/2) x 0, rotP (π/2) x 1⟩ : ℂ) =
      Complex.I * (⟨x 0,x 1⟩ : ℂ) := by
    apply Complex.ext <;> simp [rotP_apply0,rotP_apply1]
  have ei : Complex.I^6 = -1 := by
    rw [show 6 = 2 * 3 by decide, pow_mul, Complex.I_sq]; norm_num
  rw [bond,bond,e,LinearIsometryEquiv.norm_map,mul_div_assoc,mul_pow,ei,neg_one_mul]

private lemma Tmark (ℓ q : ℝ) (X : Set Plane) (x : Plane) :
    mark ℓ q (T '' X) (T x) = -mark ℓ q X x := by
  classical
  rw [mark, mark, Tgood]
  split
  · rw [← (Equiv.Set.image T X Tinj).tsum_eq, ← neg_div, ← tsum_neg]
    congr 1
    refine tsum_congr fun y => ?_
    change (if near ℓ (T x) (T y) then bond (T y - T x) else 0) = _
    rw [Tnear,Tsub,Tbond]
    split <;> simp
  · simp

private lemma no_line {P : Measure Config} (hs : Stationary P) (hd : density P ≠ ⊤)
    (c : ℝ) : ∀ᵐ S ∂P, ∀ x ∈ S.val, x 1 ≠ c := by
  let B := {x : Plane | x 1 = c}
  have mb : MeasurableSet B := measurableSet_eq_fun (continuous_coord _).measurable measurable_const
  let L : Plane →ₗ[ℝ] ℝ := { toFun := fun x => x 1
                             map_add' := by intros; rfl
                             map_smul' := by intros; rfl }
  have hz : volume B = 0 := by
    rw [← measure_preimage_add_right (μ := volume) !₂[0,c]]
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume (LinearMap.ker L) ?_)
    · intro x hx
      change x 1 + (!₂[0,c] : Plane) 1 = c at hx
      change x 1 = 0
      simpa using hx
    · intro e
      have h : (!₂[0,1] : Plane) ∈ LinearMap.ker L := e.symm ▸ Submodule.mem_top
      change (!₂[0,1] : Plane) 1 = 0 at h
      simp at h
  have he := intensity_eq hs hd mb
  rw [hz,mul_zero] at he
  filter_upwards [(lintegral_eq_zero_iff
    ((Measure.measurable_coe mb).comp Config.measurable_meas)).mp he] with S hS
  intro x hx h
  change S.meas B = 0 at hS
  rw [Config.meas_apply _ mb, Measure.count_eq_zero_iff] at hS
  exact (show (B ∩ S.val).Nonempty from ⟨x,h,hx⟩).ne_empty hS

theorem broken_of_mean {P : Measure Config} (hs : Stationary P) (hn : Integrable (N 0) P)
    {ℓ q : ℝ} (hne : 0 < ‖∫ S, h ℓ q 0 S ∂P‖) : Broken P := by
  have hd : density P ≠ ⊤ := by
    rw [density_eq]
    have h := hn.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h
    simpa [N_eq,Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (cnt_ne_top _ _)]
      using h.ne
  refine ⟨π/2, fun eq => ?_⟩
  let R := fun S => (rotate (π/2) S).shift !₂[1,0]
  have hr : P.map R = P := by
    change P.map (Config.shift !₂[1,0] ∘ rotate (π/2)) = _
    rw [← Measure.map_map (Config.measurable_shift' _) (rotate_meas _),eq,hs.shift]
  have e : (fun S => h ℓ q 0 (R S)) =ᵐ[P] fun S => -h ℓ q 0 S := by
    filter_upwards [no_line hs hd 0,no_line hs hd 1] with S h₀ h₁
    have im : (R S).val = T '' S.val := by
      change (fun y => y + !₂[1,0]) '' (rotP (π/2) '' S.val) = _
      rw [image_image]; rfl
    rw [h, tr_zero, G,G, im, ← (Equiv.Set.image T S.val Tinj).tsum_eq, ← tsum_neg]
    refine tsum_congr fun x => ?_
    have hm : T x.val ∈ Local.square 0 1 ↔ x.val ∈ Local.square 0 1 := by
      simp only [Local.square, mem_ofPred, Fin.forall_fin_two, (Tx _).1, (Tx _).2,
        PiLp.zero_apply, zero_add]
      have := h₀ _ x.property
      have := h₁ _ x.property
      grind
    change (Local.square 0 1).indicator _ (T x.val) = _
    by_cases hx : x.val ∈ Local.square 0 1
    · rw [indicator_of_mem (hm.mpr hx),indicator_of_mem hx,Tmark]
    · rw [indicator_of_notMem (mt hm.mp hx),indicator_of_notMem hx,neg_zero]
  have hi := integral_congr_ae e
  have mR : Measurable R := (Config.measurable_shift' _).comp (rotate_meas _)
  rw [← integral_map mR.aemeasurable (h_meas ℓ q).aestronglyMeasurable, hr, integral_neg] at hi
  apply norm_pos_iff.mp hne
  linear_combination (norm := ring) hi / 2

end Orient
