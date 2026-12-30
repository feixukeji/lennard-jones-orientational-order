import LJ.Num.TauSol

/-!
# Dependence of the interpolants on the data

The interpolation operator is a continuous linear bijection, so a solution is determined by its
free data and its node data.  Hence it is bounded by the data, and it depends measurably on a
parameter if the data do.
-/

open Set Filter Topology
open scoped Real ENNReal

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData positiveData K S densityBound cardinalSeries D Q)
open LJ (jet sys extras)

/-- The interpolation operator as a continuous linear map. -/
noncomputable def sysL : (X × X) →L[ℝ] (X × X) :=
  (ContinuousLinearMap.fst ℝ X X - S.comp (ContinuousLinearMap.snd ℝ X X)).prod
    (ContinuousLinearMap.snd ℝ X X - S.comp (ContinuousLinearMap.fst ℝ X X))

lemma sysL_apply (x : X × X) : sysL x = sys x := rfl

lemma exists_inv (h : Function.Bijective sys) :
    ∃ R : (X × X) →L[ℝ] (X × X), ∀ x, R (sys x) = x := by
  let e := ContinuousLinearEquiv.ofBijective sysL
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  exact ⟨e.symm, fun x => e.symm_apply_apply x⟩

/-- `p` and `q` are the data of an interpolant with values `u0` and slopes `u1` at the nodes, whose
transform vanishes to second order at the nodes. -/
structure Interp (u0 u1 : ℝ → ℝ) (p q : CardinalData) : Prop where
  a0 : ∀ n : Node, HJ p q 0 n.val = u0 n.val
  a1 : ∀ n : Node, HJ p q 1 n.val = u1 n.val
  b0 : ∀ n : Node, HJ q p 0 n.val = 0
  b1 : ∀ n : Node, HJ q p 1 n.val = 0

lemma eq_of_interp {p q : CardinalData} {t t' : ℝ → ℝ} (h0 : ∀ n : Node, HJ p q 0 n.val = t n.val)
    (h1 : ∀ n : Node, HJ p q 1 n.val = t' n.val) (ni : Node × Bool) :
    (p.x - S q.x) ni =
      jet (fun s => t s - K (extras q) 0 s) (fun s => t' s - K (extras q) 1 s) ni := by
  obtain ⟨n, i⟩ := ni
  obtain ⟨e0, e1⟩ := LJ.Hf_node p q n
  have a0 := h0 n
  have a1 := h1 n
  rw [HJ_zero] at a0
  rw [HJ_one] at a1
  rw [a0] at e0
  rw [a1] at e1
  have hq := (OAI.SharpPlanar.Q_pos n.val).ne'
  change p.x (n, i) - S q.x (n, i) = _
  rw [OAI.SharpPlanar.S_apply]
  unfold OAI.SharpPlanar.Scoords jet
  cases i
  · simp only [Bool.false_eq_true, if_false]
    field_simp
    linarith
  · simp only [if_true]
    field_simp
    linear_combination (D n.val) * e0 - e1

/-- The right side of the interpolation system. -/
lemma sys_coords {u0 u1 : ℝ → ℝ} {p q : CardinalData} (h : Interp u0 u1 p q) (ni : Node × Bool) :
    (sys (p.x, q.x)).1 ni =
      jet (fun s => u0 s - K (extras q) 0 s) (fun s => u1 s - K (extras q) 1 s) ni ∧
    (sys (p.x, q.x)).2 ni =
      jet (fun s => 0 - K (extras p) 0 s) (fun s => 0 - K (extras p) 1 s) ni :=
  ⟨eq_of_interp h.a0 h.a1 ni, eq_of_interp (t := fun _ => 0) (t' := fun _ => 0) h.b0 h.b1 ni⟩

/-! ### Bounds -/

/-- The size of the free data. -/
noncomputable def exN (p : CardinalData) : ℝ := |p.C| + |p.c₀| + |p.d₀|

lemma exN_nonneg (p : CardinalData) : 0 ≤ exN p := by unfold exN; positivity

lemma V_le (p : CardinalData) : 25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖) ≤
    (25 + densityBound) * (exN p + ‖p.x‖) := by
  have hd := OAI.SharpPlanar.densityBound_nonneg
  have h1 := abs_nonneg p.C
  have h2 := abs_nonneg p.c₀
  have h3 := abs_nonneg p.d₀
  have h4 := norm_nonneg p.x
  unfold exN
  nlinarith [mul_nonneg hd h1]

lemma HJ_exN_le (p q : CardinalData) {s : ℝ} (hs : 0 ≤ s) :
    |HJ p q 0 s| ≤ 4 * (25 + densityBound) * (exN p + ‖p.x‖ + (exN q + ‖q.x‖)) := by
  have h1 := abs_cardinalSeries_le p 0 s
  have h2 := OAI.SharpPlanar.K_bound q 0 hs
  have h3 : OAI.SharpPlanar.kernelEnvelope 0 s ≤ 29 / 10 := by
    rcases kernelEnvelope_le 0 (s := s) (t := 0) hs with h | h
    · simpa using h
    · exact absurd h (lt_irrefl 0)
  have hd := OAI.SharpPlanar.densityBound_nonneg
  have v1 := V_le p
  have v2 := V_le q
  have w1 : 0 ≤ exN p + ‖p.x‖ := add_nonneg (exN_nonneg p) (norm_nonneg _)
  have w2 : 0 ≤ exN q + ‖q.x‖ := add_nonneg (exN_nonneg q) (norm_nonneg _)
  rw [pow_zero, mul_one] at h1
  have e : HJ p q 0 s = cardinalSeries p 0 s + K q 0 s := by
    unfold HJ Hex; simp
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 : |K q 0 s| ≤ (25 + densityBound) * (exN q + ‖q.x‖) * (29 / 10) :=
    h2.trans (mul_le_mul v2 h3 (OAI.SharpPlanar.kernelEnvelope_nonneg _ _)
      (mul_nonneg (by positivity) w2))
  have h5 := h1.trans v1
  nlinarith [mul_nonneg (show 0 ≤ 25 + densityBound by positivity) w1,
    mul_nonneg (show 0 ≤ 25 + densityBound by positivity) w2]

/-- An interpolant is bounded by its data. -/
theorem interp_bound (hb : Function.Bijective sys) : ∃ C : ℝ, 0 < C ∧
    ∀ (u0 u1 : ℝ → ℝ) (p q : CardinalData) (W : ℝ), Interp u0 u1 p q → exN p ≤ W → exN q ≤ W →
      (∀ n : Node, |u0 n.val| + |u1 n.val| ≤ W * Real.exp (-(1877 / 10000) * (n.val : ℝ))) →
      ∀ s : ℝ, 0 ≤ s → |HJ p q 0 s| ≤ C * W ∧ |HJ q p 0 s| ≤ C * W := by
  obtain ⟨R, hR⟩ := exists_inv hb
  have hd := OAI.SharpPlanar.densityBound_nonneg
  set B := 25 + densityBound with hB
  have hB0 : 0 < B := by positivity
  set M := 179 / 100 * (1 + B) * 37 * 6 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨8 * B * (1 + ‖R‖ * M), by positivity, fun u0 u1 p q W h hp hq hu s hs => ?_⟩
  have hW : 0 ≤ W := (exN_nonneg p).trans hp
  have ex : ∀ r : CardinalData, exN r ≤ W → ∀ n : ℕ, |K (extras r) 0 n| + |K (extras r) 1 n| ≤
      B * W * (37 * Real.exp (-(1877 / 10000) * (n : ℝ))) := by
    intro r hr n
    refine K_node_le ?_ n
    refine (V_le (extras r)).trans (mul_le_mul_of_nonneg_left ?_ hB0.le)
    unfold extras exN
    rw [norm_zero, add_zero]; exact hr
  have g1 : ‖(sys (p.x, q.x)).1‖ ≤ M * W := by
    refine (jet_norm_le (W := (1 + B) * W) (by positivity) (fun ni => (sys_coords h ni).1)
      fun n => ?_).trans (le_of_eq (by rw [hM]; ring))
    have h1 := hu n
    have h2 := ex q hq n.val
    have h3 := abs_sub (u0 n.val) (K (extras q) 0 n.val)
    have h4 := abs_sub (u1 n.val) (K (extras q) 1 n.val)
    have h5 : 0 ≤ W * Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by positivity
    nlinarith
  have g2 : ‖(sys (p.x, q.x)).2‖ ≤ M * W := by
    refine (jet_norm_le (W := (1 + B) * W) (by positivity) (fun ni => (sys_coords h ni).2)
      fun n => ?_).trans (le_of_eq (by rw [hM]; ring))
    have h2 := ex p hp n.val
    have h5 : 0 ≤ W * Real.exp (-(1877 / 10000) * (n.val : ℝ)) := by positivity
    rw [zero_sub, zero_sub, abs_neg, abs_neg]
    nlinarith
  have hx : ‖((p.x, q.x) : X × X)‖ ≤ ‖R‖ * (M * W) := by
    rw [← hR (p.x, q.x)]
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact max_le g1 g2
  have hx1 : ‖p.x‖ ≤ ‖R‖ * (M * W) := (norm_fst_le ((p.x, q.x) : X × X)).trans hx
  have hx2 : ‖q.x‖ ≤ ‖R‖ * (M * W) := (norm_snd_le ((p.x, q.x) : X × X)).trans hx
  have e : 8 * B * (1 + ‖R‖ * M) * W = 4 * B * ((W + ‖R‖ * (M * W)) + (W + ‖R‖ * (M * W))) := by ring
  rw [e]
  constructor
  · exact (HJ_exN_le p q hs).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · exact (HJ_exN_le q p hs).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-! ### Measurability -/

lemma lcd_extras (p : CardinalData) : lcd 1 (extras p) (positiveData p.x) = p := by
  obtain ⟨C, c, d, x⟩ := p
  simp [lcd, extras, positiveData]

lemma extras_eq (p : CardinalData) : extras p = lcd p.C ⟨1, 0, 0, 0⟩
    (lcd p.c₀ ⟨0, 1, 0, 0⟩ (lcd p.d₀ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 0⟩)) := by
  simp [lcd, extras]

/-- The value of an interpolant at a point as a continuous linear function of the sequences. -/
lemma exists_eval (s : ℝ) (hs : 0 ≤ s) : ∃ L : (X × X) →L[ℝ] ℝ,
    ∀ y : X × X, L y = HJ (positiveData y.1) (positiveData y.2) 0 s := by
  have hl : ∀ (a : ℝ) (y z : X), positiveData (a • y + z) = lcd a (positiveData y) (positiveData z) := by
    intro a y z; simp [lcd, positiveData]
  have h1 : ∀ (a : ℝ) (y z : X × X),
      HJ (positiveData (a • y + z).1) (positiveData (a • y + z).2) 0 s =
        a * HJ (positiveData y.1) (positiveData y.2) 0 s +
          HJ (positiveData z.1) (positiveData z.2) 0 s := by
    intro a y z
    rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hl, hl, HJ_lcd]
  have h0 : HJ (positiveData (0 : X × X).1) (positiveData (0 : X × X).2) 0 s = 0 := by
    have := h1 1 0 0
    rw [one_smul, add_zero] at this
    linarith
  let L : (X × X) →ₗ[ℝ] ℝ :=
    { toFun := fun y => HJ (positiveData y.1) (positiveData y.2) 0 s
      map_add' := fun y z => by have := h1 1 y z; rw [one_smul] at this; rw [this, one_mul]
      map_smul' := fun a y => by
        have := h1 a y 0
        rw [add_zero, h0, add_zero] at this
        exact this }
  have hd := OAI.SharpPlanar.densityBound_nonneg
  refine ⟨L.mkContinuous (8 * (25 + densityBound)) fun y => ?_, fun y => rfl⟩
  have h2 := HJ_exN_le (positiveData y.1) (positiveData y.2) hs
  have e : ∀ x : X, exN (positiveData x) = 0 := fun x => by simp [exN, positiveData]
  rw [e, e, zero_add, zero_add] at h2
  change |HJ (positiveData y.1) (positiveData y.2) 0 s| ≤ _
  refine h2.trans ?_
  change 4 * (25 + densityBound) * (‖y.1‖ + ‖y.2‖) ≤ _
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  nlinarith

lemma measurable_clm {α : Type*} [MeasurableSpace α] (L : X →L[ℝ] ℝ) {g : α → X}
    (hg : ∀ ni, Measurable fun t => g t ni) : Measurable fun t => L (g t) := by
  classical
  have h : ∀ t, Tendsto (fun F : Finset (Node × Bool) => ∑ ni ∈ F, g t ni *
      L (lp.single (E := fun _ : Node × Bool => ℝ) 1 ni 1)) atTop (𝓝 (L (g t))) := by
    intro t
    have h1 := (lp.hasSum_single (E := fun _ : Node × Bool => ℝ) (p := 1) ENNReal.one_ne_top (g t))
    have h2 := L.hasSum h1
    refine h2.congr fun F => Finset.sum_congr rfl fun ni _ => ?_
    have e : lp.single (E := fun _ : Node × Bool => ℝ) 1 ni (g t ni) =
        (g t ni) • lp.single (E := fun _ : Node × Bool => ℝ) 1 ni 1 := by
      have h3 := single_lin ni (g t ni) 1 0
      rw [mul_one, add_zero] at h3
      have h4 : lp.single (E := fun _ : Node × Bool => ℝ) 1 ni (0 : ℝ) = 0 := by
        have := norm_single ni 0
        rw [abs_zero] at this
        exact norm_eq_zero.mp this
      rw [h3, h4, add_zero]
    dsimp only
    rw [e, map_smul, smul_eq_mul]
  refine measurable_of_tendsto_metrizable' atTop (fun F => ?_) (tendsto_pi_nhds.mpr h)
  exact Finset.measurable_sum _ fun ni _ => (hg ni).mul_const _

/-- The free data depend measurably on the parameter. -/
structure MeasEx {α : Type*} [MeasurableSpace α] (p : α → CardinalData) : Prop where
  C : Measurable fun t => (p t).C
  c : Measurable fun t => (p t).c₀
  d : Measurable fun t => (p t).d₀

lemma MeasEx.K {α : Type*} [MeasurableSpace α] {p : α → CardinalData} (h : MeasEx p) (k : ℕ)
    (s : ℝ) : Measurable fun t => K (extras (p t)) k s := by
  simp only [extras_eq, K_lcd]
  exact (h.C.mul_const _).add ((h.c.mul_const _).add ((h.d.mul_const _).add_const _))

lemma MeasEx.HJ {α : Type*} [MeasurableSpace α] {p q : α → CardinalData} (h : MeasEx p)
    (h' : MeasEx q) (s : ℝ) : Measurable fun t => HJ (extras (p t)) (extras (q t)) 0 s := by
  have e : ∀ t, LJCheck.HJ (extras (p t)) (extras (q t)) 0 s =
      (cardinalSeries (extras (p t)) 0 s) + (OAI.SharpPlanar.K (extras (q t)) 0 s) := fun t => by
    unfold LJCheck.HJ Hex; simp
  simp only [e]
  refine Measurable.add ?_ (h'.K 0 s)
  simp only [extras_eq, cardinalSeries_lcd]
  exact (h.C.mul_const _).add ((h.c.mul_const _).add ((h.d.mul_const _).add_const _))

/-- An interpolant depends measurably on its data. -/
theorem interp_measurable (hb : Function.Bijective sys) {α : Type*} [MeasurableSpace α]
    {p q : α → CardinalData} {u0 u1 : α → ℝ → ℝ} (hp : MeasEx p) (hq : MeasEx q)
    (h0 : ∀ n : Node, Measurable fun t => u0 t n.val)
    (h1 : ∀ n : Node, Measurable fun t => u1 t n.val)
    (h : ∀ t, Interp (u0 t) (u1 t) (p t) (q t)) {s : ℝ} (hs : 0 ≤ s) :
    (Measurable fun t => HJ (p t) (q t) 0 s) ∧ Measurable fun t => HJ (q t) (p t) 0 s := by
  obtain ⟨R, hR⟩ := exists_inv hb
  have m1 : ∀ ni, Measurable fun t => (sys ((p t).x, (q t).x)).1 ni := by
    intro ni
    simp only [fun t => (sys_coords (h t) ni).1]
    unfold jet
    split
    · exact (((h1 _).sub (hq.K 1 _)).sub (((h0 _).sub (hq.K 0 _)).const_mul _)).div_const _
    · exact ((h0 _).sub (hq.K 0 _)).div_const _
  have m2 : ∀ ni, Measurable fun t => (sys ((p t).x, (q t).x)).2 ni := by
    intro ni
    simp only [fun t => (sys_coords (h t) ni).2]
    unfold jet
    split
    · exact (((hp.K 1 _).const_sub _).sub (((hp.K 0 _).const_sub _).const_mul _)).div_const _
    · exact ((hp.K 0 _).const_sub _).div_const _
  have key : ∀ L : (X × X) →L[ℝ] ℝ, Measurable fun t => L ((p t).x, (q t).x) := by
    intro L
    have e : ∀ t, L ((p t).x, (q t).x) =
        ((L.comp R).comp (ContinuousLinearMap.inl ℝ X X)) (sys ((p t).x, (q t).x)).1 +
          ((L.comp R).comp (ContinuousLinearMap.inr ℝ X X)) (sys ((p t).x, (q t).x)).2 := by
      intro t
      have e1 : L ((p t).x, (q t).x) = (L.comp R) (sys ((p t).x, (q t).x)) := by
        rw [ContinuousLinearMap.comp_apply, hR]
      rw [e1, ContinuousLinearMap.comp_apply _ (ContinuousLinearMap.inl ℝ X X),
        ContinuousLinearMap.comp_apply _ (ContinuousLinearMap.inr ℝ X X), ← map_add]
      congr 1
      ext <;> simp
    simp only [e]
    exact (measurable_clm _ m1).add (measurable_clm _ m2)
  have split : ∀ a c : CardinalData, HJ a c 0 s =
      1 * HJ (extras a) (extras c) 0 s + HJ (positiveData a.x) (positiveData c.x) 0 s := by
    intro a c
    rw [← HJ_lcd, lcd_extras, lcd_extras]
  obtain ⟨L, hL⟩ := exists_eval s hs
  constructor
  · simp only [fun t => split (p t) (q t)]
    refine ((hp.HJ hq s).const_mul 1).add ?_
    have := key L
    simpa only [hL] using this
  · simp only [fun t => split (q t) (p t)]
    refine ((hq.HJ hp s).const_mul 1).add ?_
    have := key (L.comp ((ContinuousLinearMap.snd ℝ X X).prod (ContinuousLinearMap.fst ℝ X X)))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hL] using this

lemma Sol.interp {U : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {o1 o2 : ℕ} {p q : CardinalData}
    (H : Sol U d o1 o2 p q) : Interp (U 0) (U 1) p q :=
  ⟨fun n => H.node1 n 0 (by norm_num), fun n => H.node1 n 1 (by norm_num),
    fun n => H.node2 n 0 (by norm_num), fun n => H.node2 n 1 (by norm_num)⟩

end LJCheck
