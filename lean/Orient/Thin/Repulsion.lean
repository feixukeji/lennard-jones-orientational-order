import Orient.Thin.Anchors

/-! At the closest scale `t` a single neighbour costs order `t⁻⁶` or
more. Even a coarse `t⁻⁴` packing estimate then controls the attraction. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

def Spaced (t : ℝ) (S : Config) := ∀ x ∈ S.val, ∀ y ∈ S.val, x ≠ y → t ≤ ‖x-y‖

lemma lift_spaced {p : Period} {t : ℝ} (ht : t ≤ p.L) (S : Config)
    (h : ∀ x ∈ p.central S, ∀ y ∈ p.central S, x ≠ y → t ≤ d p x y) :
    Spaced t (p.lift S) := by
  intro a ha b hb hab
  obtain ⟨x,hx,v,rfl⟩ := mem_iUnion₂.mp ha
  obtain ⟨y,hy,w,rfl⟩ := mem_iUnion₂.mp hb
  change t ≤ ‖p.shift v + x - (p.shift w + y)‖
  by_cases e : x = y
  · subst y
    rw [add_sub_add_right_eq_sub,← p.shift_sub]
    exact ht.trans (p.shift_lower (sub_ne_zero.mpr (by rintro rfl; contradiction)))
  · refine (h x hx y hy e).trans ((d_le p x y (v-w)).trans ?_)
    rw [p.shift_sub,show x-y + (p.shift v-p.shift w) = p.shift v+x-(p.shift w+y) by abel]

private lemma packing_count : ∃ K : ℝ, 0 < K ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
    ∀ {S : Config}, Spaced t S → ∀ r, cnt S r ≤ ENNReal.ofReal (K / t^4) := by
  obtain ⟨K,hK,_,_,h⟩ := packing_all (ρ := 1) one_pos
  refine ⟨25*K,by positivity,fun {t} ht ht1 {S} hs r => ?_⟩
  have hf : (Exp.cell r ∩ S.val).Finite := by
    obtain ⟨R,hR⟩ := (isBounded_square (intPt r) 1).exists_norm_le
    exact (S.2 R).subset fun x hx => ⟨hx.2,mem_closedBall_zero_iff.mpr (hR _ hx.1)⟩
  let y := fun x : Plane => t⁻¹ • x
  have e (a b) : ‖y a - y b‖ = ‖a-b‖ / t := by
    rw [show y a - y b = t⁻¹ • (a-b) by rw [smul_sub],norm_smul,
      Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  have hy : Local.Sep 1 y hf.toFinset := by
    intro a ha b hb hab
    rw [e,le_div_iff₀ ht,one_mul]
    exact hs a (hf.mem_toFinset.mp ha).2 b (hf.mem_toFinset.mp hb).2 hab
  have hb := h _ y hy (y (intPt r)) (2/t) (by positivity) fun x hx => by
    rw [e]; exact div_le_div_of_nonneg_right (norm_cell (hf.mem_toFinset.mp hx).1) ht.le
  rw [cnt,Config.meas_apply _ (measurableSet_cell r),Measure.count_apply_finite _ hf,
    ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (hb.trans ?_)
  have h1 : 1+(2/t)^2 ≤ 5/t^2 := by
    rw [div_pow,← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity)]
    nlinarith
  calc K * (1+(2/t)^2)^2 ≤ K * (5/t^2)^2 := by gcongr
    _ = _ := by field_simp; ring

lemma packing_field {n : ℝ} (hn : 2 < n) : ∃ K : ℝ, 0 < K ∧ ∀ {t : ℝ},
    0 < t → t ≤ 1 → ∀ {S : Config}, Spaced t S → ∀ a, nb n S a ≤ ENNReal.ofReal (K / t^4) := by
  obtain ⟨K,hK,h⟩ := packing_count
  have hk := kap_ne_top hn
  have h1 : 1 ≤ (kap n).toReal := by simpa using ENNReal.toReal_mono hk (one_le_kap n)
  refine ⟨5^n * (kap n).toReal * K,by positivity,fun {t} ht ht1 {S} hs a => ?_⟩
  have h2 : Tf n S (idx a) ≤ kap n * ENNReal.ofReal (K/t^4) := by
    rw [← tsum_kw n (idx a),← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (h ht ht1 hs i) _
  refine (nb_le_Tf (by linarith : 0 ≤ n) S (mem_cell_idx a)).trans ((mul_le_mul_right h2 _).trans ?_)
  rw [← ENNReal.ofReal_toReal hk, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1; ring)

private lemma field_add_one {m n D : ℝ} (hn : 2 < n) (hm : n < m) (hD : 0 < D)
    (hV : ∀ r : ℝ, 0 ≤ r → -(D * (1+r)^(-n)) ≤ Gen.V m n r)
    {S : Config} {x y : Plane} (hy : y ∈ S.val) (ht : nb n S x ≠ ⊤) :
    Gen.V m n (dist x y) - D * (nb n S x).toReal ≤ wx m n S x := by
  let a : S.val := ⟨y,hy⟩
  let f := fun z : S.val => if z = a then Gen.V m n (dist x y) else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := {a}) fun z hz =>
    ite_eq_right (by simpa using hz)
  have hv := (Exp.summable_iff hn hm S x).mpr ht
  unfold Exp.nb at ht ⊢
  rw [Config.lintegral_meas] at ht ⊢
  have hk : Summable fun z : S.val => kd n (x-z.val) :=
    (ENNReal.summable_toReal ht).congr fun z => ENNReal.toReal_ofReal (kd_pos n _).le
  have he : (∑' z, f z) = Gen.V m n (dist x y) := by simp [f]
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    tsum_congr fun z : S.val => ENNReal.toReal_ofReal (kd_pos n (x-z.val)).le,
    ← tsum_mul_left,← he,← hf.tsum_sub (hk.mul_left D)]
  refine (hf.sub (hk.mul_left D)).tsum_le_tsum (fun z => ?_) hv
  by_cases hz : z = a
  · subst z
    change f a - D * kd n (x-y) ≤ Gen.V m n (dist x y)
    simp only [f,ite_true]
    exact sub_le_self _ (mul_nonneg hD.le (kd_pos _ _).le)
  · simp only [f,ite_eq_right hz,zero_sub,kd,← dist_eq_norm]
    exact hV _ dist_nonneg

theorem repulsion (w : Window) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ {t : ℝ}, 0 < t → t ≤ η₀ →
      ∀ {S : Config}, Spaced t S → ∀ {x y : Plane}, y ∈ S.val →
      0 < dist x y → dist x y < 2*t → w.hi + 2 ≤ wx w.m w.n S x := by
  have hn : 2 < w.n := by linarith [w.hn]
  obtain ⟨D,hD,hV,_⟩ := V_bounds hn w.hm
  obtain ⟨c,C,hc,hC,hv⟩ := V_ge_pow hn w.hm
  obtain ⟨K,hK,hk⟩ := packing_field hn
  let A := |w.hi| + 2 + C + D*K
  have ha : 0 < A := by unfold A; positivity
  let η₀ := min (1/2 : ℝ) (c/(64*A))
  have hη : η₀ ≤ 1/2 := min_le_left _ _
  refine ⟨η₀,by unfold η₀; positivity,by linarith,fun {t} ht ht' {S} hs {x y} hy hd hd' => ?_⟩
  have ht1 : t ≤ 1 := by linarith
  have hnb := hk ht ht1 hs x
  have hm : 6 ≤ w.m := w.hn.trans w.hm.le
  have hh : (2*t)^(-6 : ℝ) ≤ (dist x y)^(-w.m) := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 2*t) (by linarith)
      (by linarith : -w.m ≤ -6)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos hd hd'.le (by linarith)
  rw [Real.rpow_neg (by positivity),show (6 : ℝ) = ↑(6 : ℕ) by norm_num,
    Real.rpow_natCast] at hh
  have hsmall : 64*A*t ≤ c := by
    have h := (le_div_iff₀ (by positivity : 0 < 64*A)).mp (ht'.trans (min_le_right _ _))
    linarith
  have hmain : A / t^4 ≤ c * ((2*t)^6)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : 64*A*t^2 ≤ c :=
      (mul_le_mul_of_nonneg_left (by nlinarith : t^2 ≤ t) (by positivity : 0 ≤ 64*A)).trans hsmall
    linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ t^4)]
  have h0 : |w.hi|+2+C ≤ (|w.hi|+2+C) / t^4 :=
    le_div_self (by positivity) (by positivity) (pow_le_one₀ ht.le ht1)
  refine le_trans ?_ (field_add_one hn w.hm hD hV hy (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnb))
  have h1 := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hnb) hD.le
  have h2 := hmain.trans (mul_le_mul_of_nonneg_left hh hc.le)
  unfold A at h2
  rw [add_div,mul_div_assoc] at h2
  linarith [hv _ hd,le_abs_self w.hi]

end Orient.Thin
