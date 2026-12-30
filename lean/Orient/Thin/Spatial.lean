import Orient.Thin.Plane

/-! Uniform comparison of the periodized integrable envelope with
the sixth-power kernel of the shortest distance. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical
namespace Orient.Thin

def K6 (p : Period) (x y : Plane) := ((1+d p x y)^6)⁻¹

lemma d_nonneg (p : Period) (x y : Plane) : 0 ≤ d p x y :=
  le_ciInf (f := fun v => ‖x-y+p.shift v‖) fun _ => norm_nonneg _

lemma d_triangle (p : Period) (x y z : Plane) : d p x z ≤ d p x y + d p y z := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun v => sub_le_iff_le_add.mpr ?_
  rw [add_comm,← sub_le_iff_le_add]
  refine le_ciInf fun w => sub_le_iff_le_add.mpr ?_
  refine (d_le _ _ _ (v+w)).trans ?_
  rw [p.shift_add,show x-z+(p.shift v+p.shift w) = (x-y+p.shift v)+(y-z+p.shift w) by abel]
  rw [add_comm ‖y-z+p.shift w‖]
  exact norm_add_le _ _

lemma K6_pos (p : Period) (x y : Plane) : 0 < K6 p x y := by
  have := d_nonneg p x y
  unfold K6
  positivity

lemma K6_le_one (p : Period) (x y : Plane) : K6 p x y ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (d_nonneg p x y)))

lemma K6_symm (p : Period) (x y : Plane) : K6 p x y = K6 p y x := by
  rw [K6,K6,d_symm]

lemma kd_six (x : Plane) : kd 6 x = ((1+‖x‖)^6)⁻¹ := by
  rw [kd,Real.rpow_neg (by positivity),show (6 : ℝ) = ↑(6 : ℕ) by norm_num,Real.rpow_natCast]

lemma K6_le_envelope {p : Period} (hp : 4 < p.L) (x y : Plane) :
    K6 p x y ≤ envelope 6 p (x-y) := by
  by_contra! he
  have hf : ∀ᶠ r in 𝓝[>] (d p x y), envelope 6 p (x-y) < ((1+r)^6)⁻¹ := by
    have := d_nonneg p x y
    have hc : ContinuousAt (fun r : ℝ => ((1+r)^6)⁻¹) (d p x y) :=
      ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id).pow 6 |>.inv₀
        (by change (1 + d p x y)^6 ≠ 0; positivity)
    exact hc.continuousWithinAt.eventually (lt_mem_nhds he)
  obtain ⟨r,hr,hr'⟩ := (hf.and self_mem_nhdsWithin).exists
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt (f := fun v => ‖x-y+p.shift v‖) hr'
  have h := (envelope_sum hp (by norm_num : (2:ℝ) < 6) (x-y)).le_tsum v fun _ _ => (kd_pos _ _).le
  rw [kd_six] at h
  exact hr.not_ge ((inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hv.le _) _)).trans h)

lemma K6_integral {p : Period} (hp : 4 < p.L) (a : Plane) :
    Test p (K6 p a) ∧ (∫ y in p.domain, K6 p a y) ≤ ∫ y, kd 6 y := by
  obtain ⟨h,he⟩ := envelope_test hp (by norm_num : (2:ℝ) < 6) a
  have hm : Measurable (K6 p a) :=
    ((measurable_const.add ((continuous_d p).measurable.comp
      (measurable_const.prodMk measurable_id))).pow_const (6 : ℕ)).inv
  have hi : IntegrableOn (K6 p a) p.domain := h.int.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (K6_pos _ _ _).le]; exact K6_le_envelope hp a y)
  exact ⟨⟨hm,fun _ => (K6_pos _ _ _).le,hi⟩,(integral_mono hi h.int
    (K6_le_envelope hp a)).trans_eq he⟩

lemma shift_scale (p q : Period) (v) : q.L * ‖p.shift v‖ = p.L * ‖q.shift v‖ := by
  simp only [Period.shift,LinearIsometryEquiv.norm_map,norm_triPoint p.pos.le,norm_triPoint q.pos.le]
  ring

def spanSize (p : Period) := ‖p.shift (1,0)‖ + ‖p.shift (0,1)‖

lemma domain_norm {p : Period} {x : Plane} (h : x ∈ p.domain) : ‖x‖ ≤ spanSize p := by
  obtain ⟨s,hs,t,ht,rfl⟩ := h
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg ht.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs.2.le)
    (mul_le_of_le_one_left (norm_nonneg _) ht.2.le)

lemma span_scale (p q : Period) : q.L * spanSize p = p.L * spanSize q := by
  rw [spanSize,spanSize,mul_add,mul_add,shift_scale p q,shift_scale p q]

lemma envelope_six : ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Period, 4 < p.L → ∀ x y,
    envelope 6 p (x-y) ≤ C * K6 p x y := by
  let q := growing 0
  have hq : q.L = 8 := by norm_num [q,growing]
  let A := 2 * spanSize q
  let C := 3+2*A
  have ha : 0 ≤ A := by unfold A spanSize; positivity
  have hc : 0 < C := by unfold C; positivity
  have hsum := shift_summable (by linarith : 4 < q.L) (by norm_num : (2:ℝ) < 6)
  let B := ∑' v, kd 6 (q.shift v)
  have hb : 0 ≤ B := tsum_nonneg fun _ => (kd_pos _ _).le
  refine ⟨1+C^6*B,le_add_of_nonneg_right (by positivity),fun p hp x y => ?_⟩
  have e : envelope 6 p (p.fold x-p.fold y) = envelope 6 p (x-y) := by
    rw [envelope_fold,Period.fold,show x-(y-p.shift (p.index y)) = x-y+p.shift (p.index y) by abel]
    unfold envelope
    conv_rhs => rw [← (Equiv.addLeft (p.index y)).tsum_eq]
    exact tsum_congr fun v => by simp [Period.shift_add,add_assoc]
  rw [← e,K6,← d_fold_both p x y]
  let z := p.fold x-p.fold y
  let r := d p (p.fold x) (p.fold y)
  have hr : 0 ≤ r := d_nonneg _ _ _
  have hz : 8 * ‖z‖ ≤ p.L * A := by
    have h := norm_sub_le (p.fold x) (p.fold y)
    have e' := span_scale p q
    rw [hq] at e'
    unfold z A
    linarith [domain_norm (p.fold_mem x),domain_norm (p.fold_mem y)]
  have hr' : r ≤ ‖z‖ := by simpa [z,r] using d_le p (p.fold x) (p.fold y) 0
  have hbound (v : ℤ × ℤ) :
      kd 6 (z+p.shift v) ≤ C^6 * ((1+r)^6)⁻¹ * kd 6 (q.shift v) := by
    let d' := ‖z+p.shift v‖
    let t := ‖q.shift v‖
    have ht : 0 ≤ t := norm_nonneg _
    have hd : r ≤ d' := d_le _ _ _ _
    have h1 : p.L * t ≤ 8*d' + p.L*A := by
      have h := norm_sub_le (z+p.shift v) z
      rw [add_sub_cancel_left] at h
      unfold t d'
      rw [← shift_scale p q,hq]
      linarith
    have h2 : (1+r) * t ≤ (2+A)*d' + (1+r)*A := by
      apply le_of_mul_le_mul_left _ p.pos
      linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+r by positivity),
        mul_le_mul_of_nonneg_right (show 8*(1+r) ≤ p.L*(2+A) by linarith)
          (show 0 ≤ d' from hr.trans hd)]
    have h3 : (1+r)*(1+t) ≤ C*(1+d') := by
      unfold C
      nlinarith [mul_le_mul_of_nonneg_left hd ha]
    rw [kd_six,kd_six,mul_assoc,← mul_inv,← mul_pow,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm _ (C^6),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 6
  refine ((envelope_sum hp (by norm_num : (2:ℝ) < 6) z).tsum_le_tsum hbound
    (hsum.mul_left _)).trans ?_
  rw [tsum_mul_left]
  change _ * B ≤ (1+C^6*B) * ((1+r)^6)⁻¹
  rw [add_mul,mul_right_comm (C^6)]
  exact le_add_of_nonneg_left (by positivity)

end Orient.Thin
