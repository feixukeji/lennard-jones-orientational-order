import Orient.Squares
import LJExp.Exists

/-! Measurability and locality of the minimum admissible star tolerance.
We only use the infimum on the event where the tolerance set is nonempty. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ENNReal Classical

namespace Orient
variable {ℓ q t : ℝ} {X Y : Set Plane} {x : Plane}

lemma Good.mono (h : Good ℓ q X x) (ht : q ≤ t) : Good ℓ t X x := by
  obtain ⟨hx,v,hi,hv,ha,hb⟩ := h
  exact ⟨hx,v,hi,hv,ha,fun i =>
    ⟨(hb i).1.trans ht,(hb i).2.1.trans ht,(hb i).2.2⟩⟩

lemma Good.nonneg (h : Good ℓ q X x) : 0 ≤ q := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact (abs_nonneg _).trans (h 0).1

lemma good_congr (hx : x ∈ X ↔ x ∈ Y)
    (hn : ∀ y, near ℓ x y → (y ∈ X ↔ y ∈ Y)) :
    Good ℓ q X x ↔ Good ℓ q Y x := by
  have aux {A B : Set Plane} (e : x ∈ A → x ∈ B)
      (h : ∀ y, near ℓ x y → (y ∈ A ↔ y ∈ B)) : Good ℓ q A x → Good ℓ q B x := by
    rintro ⟨a,v,b,c,d,g⟩
    exact ⟨e a,v,b,fun i => ⟨(h _ (c i).2).mp (c i).1,(c i).2⟩,
      fun y hy h' => d y ((h y h').mpr hy) h',g⟩
  exact ⟨aux hx.mp hn, aux hx.mpr fun y h => (hn y h).symm⟩

namespace PerLim

def tolerance (ℓ q : ℝ) (z : Config × Plane) :=
  if Good ℓ q z.1.val z.2 then sInf {u : ℝ | Good ℓ u z.1.val z.2} else 0

lemma tol_bdd (ℓ : ℝ) (X : Set Plane) (x : Plane) :
    BddBelow {u : ℝ | Good ℓ u X x} :=
  ⟨0,fun _ h => Good.nonneg h⟩

lemma tol_meas (ℓ q : ℝ) : Measurable (tolerance ℓ q) := by
  apply measurable_of_Iio
  intro a
  let A := fun b : ℝ => {z : Config × Plane | Good ℓ b z.1.val z.2}
  have m (b) : MeasurableSet (A b) := good_meas measurable_fst measurable_snd ℓ b
  have he : tolerance ℓ q ⁻¹' Iio a =
      (A q ∩ ⋃ r : ℚ, ⋃ (_ : (r : ℝ) < a), A r) ∪ (A q)ᶜ ∩ {z | (0 : ℝ) < a} := by
    ext z
    simp only [A, mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq, mem_iUnion, exists_prop, tolerance]
    by_cases h : Good ℓ q z.1.val z.2
    · simp only [h, ite_true, true_and, not_true, false_and, or_false]
      rw [csInf_lt_iff (tol_bdd _ _ _) ⟨q,h⟩]
      constructor
      · rintro ⟨u,hu,hua⟩
        obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hua
        exact ⟨r,hr',Good.mono hu hr.le⟩
      · rintro ⟨r,hr,hr'⟩
        exact ⟨r,hr',hr⟩
    · simp [h]
  rw [he]
  exact ((m q).inter (MeasurableSet.iUnion fun r : ℚ =>
    MeasurableSet.iUnion fun _ : (r : ℝ) < a => m r)).union
    ((m q).compl.inter (measurableSet_lt measurable_const measurable_const))

lemma error_eq (ℓ q : ℝ) (S : Config) : errorSq ℓ q S =
    ∑' x : S.val, (Local.square 0 1).indicator
      (fun a => tolerance ℓ q (S,a) ^ 2) x.val := by
  unfold errorSq
  refine tsum_congr fun x => ?_
  simp [tolerance, ite_pow]

end PerLim
open PerLim

theorem errorSq_meas (ℓ q : ℝ) : Measurable (errorSq ℓ q) := by
  simp_rw [funext (error_eq ℓ q)]
  exact measurable_tsum_conf measurable_id (g := fun S =>
    (Local.square 0 1).indicator (fun a => tolerance ℓ q (S,a) ^ 2))
    (((tol_meas ℓ q).pow_const 2).indicator (measurable_snd (measurableSet_square _ _)))

theorem errorSq_local (ℓ q : ℝ) : LocalObs (errorSq ℓ q) := by
  refine ⟨2*1 + |13/10*ℓ|, fun S T he => ?_⟩
  rw [errorSq,errorSq,tsum_subtype,tsum_subtype]
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ Local.square 0 1
  · have hx := mem_closedBall_zero_iff.mp (square_subset_ball_zero _ h)
    have e := he x (by linarith [abs_nonneg (13/10*ℓ)])
    have eg (u : ℝ) : Good ℓ u S.val x ↔ Good ℓ u T.val x :=
      good_congr e fun y hy => he y (by
        linarith [le_abs_self (13/10*ℓ), hy.2, norm_le_norm_sub_add y x])
    simp only [indicator, e, eg]
  · simp [indicator,h]

theorem errorSq_bounds (ℓ : ℝ) (hq : q ≤ 1) (S : Config) :
    0 ≤ errorSq ℓ q S ∧ errorSq ℓ q S ≤ N 0 S := by
  let B := Local.square 0 1
  have fin : (B ∩ S.val).Finite := (S.2 (2*1)).subset fun _ h =>
    ⟨h.2, square_subset_ball_zero _ h.1⟩
  rw [error_eq, N, tr_zero, count, Config.meas_apply _ (measurableSet_square _ _),
    Measure.count_apply_finite _ fin, ENNReal.toReal_natCast, tsum_subtype,
    tsum_eq_sum (s := fin.toFinset) (by
      intro x hx
      by_cases h : x ∈ S.val
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ B from
          fun hb => hx (fin.mem_toFinset.mpr ⟨hb,h⟩))]
      · exact indicator_of_notMem h _)]
  constructor
  · exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ =>
      indicator_nonneg (fun _ _ => sq_nonneg _) _) _
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x hx => ?_).trans (by simp)
  obtain ⟨hb,hs⟩ := fin.mem_toFinset.mp hx
  rw [indicator_of_mem hs, indicator_of_mem hb,tolerance]
  split
  · next h =>
      exact pow_le_one₀ (le_csInf ⟨q,h⟩ (fun _ hu => Good.nonneg hu))
        ((csInf_le (tol_bdd _ _ _) h).trans hq)
  · norm_num

namespace PerLim

lemma avg_meas (ℓ q : ℝ) (s : ℕ) :
    Measurable fun S => ‖avg s (h ℓ q 0) S‖ := by
  unfold avg
  apply Measurable.norm
  apply Measurable.smul measurable_const
  exact Finset.measurable_fun_sum _ fun i _ =>
    (h_meas ℓ q).comp (Config.measurable_shift' (-(grid i)))

lemma avg_local (ℓ q : ℝ) (s : ℕ) :
    LocalObs (fun S => ‖avg s (h ℓ q 0) S‖) := by
  obtain ⟨R,hR⟩ := h_local ℓ q
  refine ⟨R + ∑ i ∈ tiles s, ‖grid i‖, fun S T he => ?_⟩
  unfold avg
  apply congrArg (fun a : ℂ => ‖((s : ℝ)^2)⁻¹ • a‖)
  refine Finset.sum_congr rfl fun i hi =>
    hR (S.shift (-(grid i))) (T.shift (-(grid i))) fun x hx => ?_
  have hm := Finset.single_le_sum (f := fun i => ‖grid i‖) (fun _ _ => norm_nonneg _) hi
  have e := he (x + grid i) ((norm_add_le _ _).trans (add_le_add hx hm))
  simpa using (S.mem_shift (z := -(grid i)) (x := x + grid i)).trans
    (e.trans (T.mem_shift (z := -(grid i)) (x := x + grid i)).symm)

lemma avg_le (ℓ q : ℝ) (s : ℕ) (S : Config) :
    ‖avg s (h ℓ q 0) S‖ ≤ (S.meas (Local.square 0 s)).toReal := by
  have fin : (Local.square 0 s ∩ S.val).Finite := (S.2 (2*s)).subset fun _ h =>
    ⟨h.2, square_subset_ball_zero _ h.1⟩
  rw [avg_h_square, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((s : ℝ)^2)⁻¹)]
  have hs : ((s : ℝ)^2)⁻¹ ≤ 1 := by
    by_cases h : s = 0
    · simp [h]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  refine (mul_le_of_le_one_left (norm_nonneg _) hs).trans ?_
  rw [G, Config.meas_apply _ (measurableSet_square _ _),
    Measure.count_apply_finite _ fin, ENNReal.toReal_natCast, tsum_subtype,
    tsum_eq_sum (s := fin.toFinset) (by
      intro x hx
      by_cases h : x ∈ S.val
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ Local.square 0 s from
          fun hb => hx (fin.mem_toFinset.mpr ⟨hb,h⟩))]
      · exact indicator_of_notMem h _)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ))
    fun x hx => ?_).trans (by simp))
  obtain ⟨hb,hs⟩ := fin.mem_toFinset.mp hx
  rw [indicator_of_mem hs, indicator_of_mem hb]
  exact mark_norm _ _ _ _

end PerLim
end Orient
