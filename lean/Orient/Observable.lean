import Orient.Measurable
import Orient.Mixing

noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient

lemma tr_zero {E : Type} (f : Config → E) : tr f 0 = f := by
  funext S
  simp [tr, Config.shift_zero]

lemma tr_tr {E : Type} (f : Config → E) (y : Plane) : tr (tr f 0) y = tr f y := by
  rw [tr_zero]

lemma N_eq : N 0 = fun S => (cnt S 0).toReal := by
  rw [N, tr_zero]
  funext S
  rw [count, cnt, cell_zero]

lemma N_meas : Measurable (N 0) := N_eq.symm ▸ (measurable_cnt 0).ennreal_toReal

lemma N_local : LocalObs (N 0) := by
  refine ⟨2*1, fun S T he => ?_⟩
  have h : Local.square 0 1 ∩ S.val = Local.square 0 1 ∩ T.val := by
    ext x
    exact and_congr_right fun hx => he x (mem_closedBall_zero_iff.mp
      (square_subset_ball_zero _ hx))
  rw [N, tr_zero, count, count, Config.meas_apply S (measurableSet_square _ _),
    Config.meas_apply T (measurableSet_square _ _), h]

lemma bond_norm (v : Plane) : ‖bond v‖ ≤ 1 := by
  have hv : ‖(⟨v 0,v 1⟩ : ℂ)‖ = ‖v‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_sq_coord, Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  rw [bond, norm_pow, norm_div, hv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases e : v = 0
  · simp [e]
  · simp [norm_ne_zero_iff.mpr e]

lemma mark_norm (ℓ q : ℝ) (X : Set Plane) (x : Plane) : ‖mark ℓ q X x‖ ≤ 1 := by
  classical
  unfold mark
  split
  · next h =>
      obtain ⟨_,v,hv,hmem,hex,_⟩ := h
      let e : Fin 6 ↪ X := ⟨fun i => ⟨v i,(hmem i).1⟩,fun _ _ h => hv (congrArg Subtype.val h)⟩
      let s := Finset.univ.map e
      rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num),
        tsum_eq_sum (s := s) (by
          intro y hy
          refine ite_eq_right fun h => hy ?_
          obtain ⟨i,hi⟩ := hex y y.property h
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)]
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
        (g := fun _ => (1 : ℝ)) fun a _ => ?_) ?_)
      · split
        · exact bond_norm _
        · simp
      · simp [s]
  · simp

lemma norm_h (ℓ q : ℝ) (S : Config) : ‖h ℓ q 0 S‖ ≤ N 0 S := by
  classical
  let B := Local.square 0 1
  have fin : (B ∩ S.val).Finite := (S.2 (2*1)).subset fun _ h =>
    ⟨h.2, square_subset_ball_zero _ h.1⟩
  rw [h, N, tr_zero, tr_zero, G, count, Config.meas_apply _ (measurableSet_square _ _),
    Measure.count_apply_finite _ fin, ENNReal.toReal_natCast, tsum_subtype,
    tsum_eq_sum (s := fin.toFinset) (by
      intro x hx
      by_cases h : x ∈ S.val
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ B from
          fun hb => hx (fin.mem_toFinset.mpr ⟨hb,h⟩))]
      · exact indicator_of_notMem h _)]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun _ => (1 : ℝ)) fun x hx => ?_) (by simp))
  obtain ⟨hb,hs⟩ := fin.mem_toFinset.mp hx
  rw [indicator_of_mem hs, indicator_of_mem hb]
  exact mark_norm _ _ _ _

lemma mark_congr {X Y : Set Plane} {x : Plane} {ℓ q : ℝ}
    (hx : x ∈ X ↔ x ∈ Y) (hn : ∀ y, near ℓ x y → (y ∈ X ↔ y ∈ Y)) :
    mark ℓ q X x = mark ℓ q Y x := by
  classical
  have test {X Y : Set Plane} (e : x ∈ X → x ∈ Y)
      (h : ∀ y, near ℓ x y → (y ∈ X ↔ y ∈ Y)) : Good ℓ q X x → Good ℓ q Y x := by
    rintro ⟨a,v,b,c,d,g⟩
    exact ⟨e a,v,b,fun i => ⟨(h _ (c i).2).mp (c i).1,(c i).2⟩,
      fun y hy h' => d y ((h y h').mpr hy) h',g⟩
  have e : Good ℓ q X x ↔ Good ℓ q Y x := ⟨test hx.mp hn, test hx.mpr fun y h => (hn y h).symm⟩
  let g := fun y => if near ℓ x y then bond (y-x) else 0
  rw [mark, mark, propext e, tsum_subtype X g, tsum_subtype Y g]
  split
  case isFalse => rfl
  congr 1
  refine tsum_congr fun y => ?_
  by_cases h : near ℓ x y
  · by_cases hy : y ∈ X
    · rw [indicator_of_mem hy, indicator_of_mem ((hn y h).mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt (hn y h).mpr hy)]
  · simp [indicator, g, h]

lemma h_local (ℓ q) : LocalObs (h ℓ q 0) := by
  refine ⟨2*1 + |13/10*ℓ|, fun S T he => ?_⟩
  rw [h, tr_zero, G, G, tsum_subtype, tsum_subtype]
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ Local.square 0 1
  · have hx := mem_closedBall_zero_iff.mp (square_subset_ball_zero _ h)
    have e := he x (by linarith [abs_nonneg (13/10*ℓ)])
    have em : mark ℓ q S.val x = mark ℓ q T.val x :=
      mark_congr e fun y hy => he y (by
        linarith [le_abs_self (13/10*ℓ), hy.2, norm_le_norm_sub_add y x])
    by_cases hx : x ∈ S.val
    · rw [indicator_of_mem hx, indicator_of_mem (e.mp hx), indicator_of_mem h, indicator_of_mem h, em]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt e.mpr hx)]
  · simp [indicator,h]

lemma h_meas (ℓ q) : Measurable (h ℓ q 0) := by rw [h,tr_zero]; exact G_meas _ _

variable {P : Measure Config} {m n μ β : ℝ}
lemma N_lp (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P) :
    MemLp (N 0) 2 P := by
  obtain ⟨C,_,hc⟩ := exp_sq hn hm hb μ (κ := 1) zero_le_one
  rw [memLp_two_iff_integrable_sq_norm N_meas.aestronglyMeasurable]
  refine ⟨(N_meas.norm.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (le_trans (lintegral_mono_ae ?_) (hc P hP 0)) ENNReal.ofReal_lt_top
  filter_upwards [Tf_ne_top hn hm hP 0] with S hS
  have hle := ENNReal.toReal_mono hS (cnt_le_Tf n S 0)
  rw [N_eq, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2,
      Real.add_one_le_exp (1 * (Tf n S 0).toReal^2)])

lemma h_lp (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P) (ℓ q) :
    MemLp (h ℓ q 0) 2 P :=
  (N_lp hn hm hb hP).mono (h_meas ℓ q).aestronglyMeasurable
    (Eventually.of_forall fun S => (norm_h ℓ q S).trans (le_abs_self _))

end Orient
