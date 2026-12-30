import Orient.Observable
import Orient.Periodic

/-! Literal square formulae behind the translations and the unit-tile sum.
No null-boundary convention is needed here. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
namespace Orient

private lemma shift_good (ℓ q : ℝ) (S : Config) (x z : Plane) :
    Good ℓ q (S.shift z).val (x+z) ↔ Good ℓ q S.val x := by
  have hn (y : Plane) : near ℓ (x+z) (y+z) ↔ near ℓ x y := by simp [near]
  constructor
  · rintro ⟨hx,v,hv,hm,ha,ht⟩
    choose w hw he using fun i => (hm i).1
    have e : v = fun i => w i + z := funext fun i => (he i).symm
    subst v
    refine ⟨S.mem_shift.mp hx,w,fun i j h => hv (congrArg (· + z) h),
      fun i => ⟨hw i,(hn _).mp (hm i).2⟩,?_,by simpa using ht⟩
    intro y hy h'
    obtain ⟨i,hi⟩ := ha _ (S.mem_shift.mpr hy) ((hn y).mpr h')
    exact ⟨i,add_right_cancel hi⟩
  · rintro ⟨hx,v,hv,hm,ha,ht⟩
    refine ⟨S.mem_shift.mpr hx,fun i => v i + z,fun _ _ h => hv (add_right_cancel h),
      fun i => ⟨S.mem_shift.mpr (hm i).1,(hn _).mpr (hm i).2⟩,?_,by simpa using ht⟩
    rintro _ ⟨y,hy,rfl⟩ h'
    obtain ⟨i,rfl⟩ := ha y hy ((hn y).mp h')
    exact ⟨i,rfl⟩

lemma shift_mark (ℓ q : ℝ) (S : Config) (x z : Plane) :
    mark ℓ q (S.shift z).val (x+z) = mark ℓ q S.val x := by
  classical
  rw [mark,mark,shift_good]
  split
  · let e : S.val ≃ (S.shift z).val :=
      Equiv.Set.image _ S.val (add_left_injective z)
    rw [← e.tsum_eq]
    congr 1
    refine tsum_congr fun y => ?_
    change (if near ℓ (x+z) (y.val+z) then bond ((y.val+z)-(x+z)) else 0) = _
    rw [show near ℓ (x+z) (y.val+z) ↔ near ℓ x y.val by simp [near],
      add_sub_add_right_eq_sub]
  · rfl

lemma shift_tile (x y : Plane) : x + -y ∈ Local.square 0 1 ↔ x ∈ Local.square y 1 := by
  rw [add_mem_square,zero_sub,neg_neg]

lemma h_eq (ℓ q : ℝ) (S : Config) (y : Plane) :
    h ℓ q y S = G ℓ q (Local.square y 1) S := by
  let e : S.val ≃ (S.shift (-y)).val := Equiv.Set.image _ S.val (add_left_injective (-y))
  rw [h,tr,G,G,← e.tsum_eq]
  refine tsum_congr fun x => ?_
  change (Local.square 0 1).indicator (mark ℓ q (S.shift (-y)).val) (x.val + -y) = _
  by_cases hx : x.val ∈ Local.square y 1
  · rw [indicator_of_mem ((shift_tile _ _).mpr hx), indicator_of_mem hx, shift_mark]
  · rw [indicator_of_notMem (mt (shift_tile _ _).mp hx),indicator_of_notMem hx]

lemma N_square (S : Config) (y : Plane) :
    N y S = count (Local.square y 1) S := by
  rw [N,tr,count,count,← lintegral_indicator_one (measurableSet_square _ _),
    ← lintegral_indicator_one (measurableSet_square _ _),Config.meas_shift]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Local.square y 1
  · rw [indicator_of_mem ((shift_tile _ _).mpr hx), indicator_of_mem hx]
    rfl
  · rw [indicator_of_notMem (mt (shift_tile _ _).mp hx),indicator_of_notMem hx]

lemma tile_subset {s : ℕ} {i : ℕ × ℕ} (hi : i ∈ tiles s) :
    Local.square (grid i) 1 ⊆ Local.square 0 s := by
  simp only [tiles, Finset.mem_product,Finset.mem_range] at hi
  have a : (i.1:ℝ)+1 ≤ s := by exact_mod_cast hi.1
  have b : (i.2:ℝ)+1 ≤ s := by exact_mod_cast hi.2
  intro x hx j
  have h := hx j
  fin_cases j <;> simp [grid] at h ⊢ <;>
    constructor <;> linarith [h.1,h.2, Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) i.2]

lemma unit_sum (s : ℕ) (g : Plane → ℂ) (x : Plane) :
    (∑ i ∈ tiles s, (Local.square (grid i) 1).indicator g x) =
      (Local.square 0 s).indicator g x := by
  by_cases hx : x ∈ Local.square 0 s
  · let i := (⌊x 0⌋₊,⌊x 1⌋₊)
    have a : 0 ≤ x 0 ∧ x 0 < s := by simpa using hx 0
    have b : 0 ≤ x 1 ∧ x 1 < s := by simpa using hx 1
    have hi : i ∈ tiles s := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.floor_lt a.1 |>.mpr a.2),
       Finset.mem_range.mpr (Nat.floor_lt b.1 |>.mpr b.2)⟩
    have hmem : x ∈ Local.square (grid i) 1 := by
      intro j
      fin_cases j
      · simpa [grid,i] using And.intro (Nat.floor_le a.1) (Nat.lt_floor_add_one (x 0))
      · simpa [grid,i] using And.intro (Nat.floor_le b.1) (Nat.lt_floor_add_one (x 1))
    rw [Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx,indicator_of_mem hmem]
    intro j _ hji
    refine indicator_of_notMem (fun hj => hji ?_) _
    have h₀ := hj 0
    have h₁ := hj 1
    simp [grid] at h₀ h₁
    exact Prod.ext (Nat.floor_eq_iff a.1 |>.mpr h₀).symm (Nat.floor_eq_iff b.1 |>.mpr h₁).symm
  · rw [indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun _ hi => indicator_of_notMem (fun h => hx (tile_subset hi h)) _

theorem avg_h_square (s : ℕ) (ℓ q : ℝ) (S : Config) :
    avg s (h ℓ q 0) S = ((s : ℝ)^2)⁻¹ • G ℓ q (Local.square 0 s) S := by
  let g := mark ℓ q S.val
  have e (B : Set Plane) (hb : B ⊆ Local.square 0 s) :
      G ℓ q B S = ∑ x ∈ S.trace (2*s), B.indicator g x := by
    rw [G,tsum_subtype,tsum_eq_sum (s := S.trace (2*s)) (by
      intro x hx
      by_cases h : x ∈ S.val
      · rw [indicator_of_mem h]
        exact indicator_of_notMem (fun h' => hx (S.mem_trace.mpr
          ⟨h,mem_closedBall_zero_iff.mp (square_subset_ball_zero _ (hb h'))⟩)) _
      · exact indicator_of_notMem h _)]
    exact Finset.sum_congr rfl fun _ hx => indicator_of_mem (S.mem_trace.mp hx).1 _
  rw [avg,e _ Subset.rfl]
  congr 1
  calc
    _ = ∑ i ∈ tiles s, ∑ x ∈ S.trace (2*s), (Local.square (grid i) 1).indicator g x :=
      Finset.sum_congr rfl fun i hi => by
        rw [show tr (h ℓ q 0) (grid i) = h ℓ q (grid i) from tr_tr _ _,h_eq,e _ (tile_subset hi)]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [unit_sum]

lemma mean_square {P : Measure Config} (hs : Stationary P) (hn : Integrable (N 0) P)
    {s : ℝ} (h : 0 ≤ s) :
    (∫ S, count (Local.square 0 s) S ∂P) = s^2 * ∫ S, N 0 S ∂P := by
  have hd : density P ≠ ⊤ := by
    rw [density_eq]
    have h' := hn.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h'
    simpa [N_eq,Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (cnt_ne_top _ _)]
      using h'.ne
  have e (t : ℝ) (ht : 0 ≤ t) :
      (∫ S, count (Local.square 0 t) S ∂P) = (density P).toReal * t^2 := by
    unfold count
    rw [integral_toReal (f := fun S : Config => S.meas (Local.square 0 t))
      (((Measure.measurable_coe (measurableSet_square _ _)).comp
      Config.measurable_meas).aemeasurable) (Filter.Eventually.of_forall fun S =>
        S.meas_lt_top_of_bdd (square_subset_ball_zero t)),
      intensity_eq hs hd (measurableSet_square _ _),volume_square _ ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [e s h,N,tr_zero,e 1 zero_le_one]
  ring

theorem loss_eq {P : Measure Config} (hs : Stationary P) (hn : Integrable (N 0) P)
    (ℓ q : ℝ) {s : ℕ} (hpos : 0 < s) :
    loss ℓ q s P = ((s:ℝ)^2)⁻¹ * ((∫ S, count (Local.square 0 s) S ∂P) -
      ∫ S, ‖G ℓ q (Local.square 0 s) S‖ ∂P) := by
  unfold loss
  simp_rw [avg_h_square,norm_smul,Real.norm_of_nonneg (show 0 ≤ ((s:ℝ)^2)⁻¹ by positivity)]
  rw [integral_const_mul,mean_square hs hn (Nat.cast_nonneg s)]
  field_simp

end Orient
