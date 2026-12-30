import Orient.Swap.Str.Concentration

/-! All scales are conditioned at once. For the columns in §7.1 one can
use weights c_{νi}/s and multipliers s². A bound on the sum of H⁴ also
gives the minimum margin, since 40/16 > 2. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Orient.Swap.Str

variable {ι : Type} {I : Finset ι} {w : ι → ℝ}

private lemma weighted_sq (hw : ∀ i ∈ I, 0 ≤ w i) (x : ι → ℝ) :
    (∑ i ∈ I, w i*x i)^2 ≤ (∑ i ∈ I, w i)*∑ i ∈ I, w i*x i^2 := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))

lemma weighted_four (hw : ∀ i ∈ I, 0 ≤ w i) (x : ι → ℝ) :
    (∑ i ∈ I, w i*x i)^4 ≤ (∑ i ∈ I, w i)^3 * ∑ i ∈ I, w i*x i^4 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (weighted_sq hw x) 2
  rw [← pow_mul,mul_pow] at h
  refine h.trans ?_
  have b := weighted_sq hw (fun i => x i^2)
  simp only [← pow_mul] at b
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq (by ring)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {G : Gibbs d} {L : ι → Vec d → E} {α : ι → ℝ}

structure Walls (G : Gibbs d) (I : Finset ι) (L : ι → Vec d → E) (α : ι → ℝ) : Prop where
  legal : ∀ i ∈ I, G.SingleWall (L i) (α i)
  rate : ∀ i ∈ I, 0 ≤ α i
  typical : ∀ i ∈ I, (1:ℝ)/2 ≤ G.P.real {x | ‖L i x‖ ≤ 1/8}

def column (I : Finset ι) (L : ι → Vec d → E) (w s : ι → ℝ) (x : Vec d) :=
  ∑ i ∈ I, w i*(s i*wallH (L i x))

def columnCost (I : Finset ι) (w s α : ι → ℝ) :=
  (∑ i ∈ I, w i)^3 * ∑ i ∈ I, w i*s i^4*(wallConstant*Real.exp (-α i/32))

omit [NormedSpace ℝ E] in
private lemma h_meas {f : Vec d → E} (m : Measurable (fun x => ‖f x‖)) :
    Measurable (fun x => wallH (f x)) :=
  Measurable.ite (measurableSet_le measurable_const m)
    ((measurable_const.sub m).pow_const 10).inv measurable_const

lemma column_meas (h : Walls G I L α) (w s : ι → ℝ) : Measurable (column I L w s) := by
  exact Finset.measurable_fun_sum _ fun i hi => measurable_const.mul
    (measurable_const.mul (h_meas (h.legal i hi).meas))

theorem column_moment (mt : MidpointTransport) (h : Walls G I L α)
    (hw : ∀ i ∈ I, 0 ≤ w i) (s : ι → ℝ) :
    Integrable (fun z => column I L w s z ^ 4) G.P ∧
      (∫ z, column I L w s z ^ 4 ∂G.P) ≤ columnCost I w s α := by
  have hm (i) (hi : i ∈ I) :=
    wall_moment G mt (h.legal i hi) (h.rate i hi) (h.typical i hi)
  let f := fun i z => w i*s i^4*wallH (L i z)^4
  let C := (∑ i ∈ I, w i)^3
  have hn : 0 ≤ C := pow_nonneg (Finset.sum_nonneg hw) _
  have fi (i) (hi : i ∈ I) : Integrable (f i) G.P := (hm i hi).1.const_mul _
  have bi := (integrable_finsetSum _ fi).const_mul C
  have le (z) : column I L w s z ^ 4 ≤ C*∑ i ∈ I, f i z := by
    simpa only [column,C,f,mul_pow,mul_assoc] using
      weighted_four hw (fun i => s i*wallH (L i z))
  have mi : Integrable (fun z => column I L w s z ^ 4) G.P :=
    bi.mono_nonneg ((column_meas h w s).pow_const 4).aestronglyMeasurable
      (.of_forall fun _ => by positivity) (.of_forall le)
  refine ⟨mi,(MeasureTheory.integral_mono mi bi le).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ fi]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hn
  rw [show f i = _ from rfl,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hm i hi).2 (mul_nonneg (hw _ hi) (by positivity))

def fourth (I : Finset ι) (L : ι → Vec d → E) (x : Vec d) :=
  ∑ i ∈ I, wallH (L i x)^4

lemma fourth_meas (h : Walls G I L α) : Measurable (fourth I L) :=
  Finset.measurable_fun_sum _ fun i hi => (h_meas (h.legal i hi).meas).pow_const _

lemma fourth_moment (mt : MidpointTransport) (h : Walls G I L α) :
    Integrable (fourth I L) G.P ∧
      (∫ z, fourth I L z ∂G.P) ≤ ∑ i ∈ I, wallConstant*Real.exp (-α i/32) := by
  have m (i) (hi : i ∈ I) := wall_moment G mt (h.legal i hi) (h.rate i hi) (h.typical i hi)
  have f := fun i hi => (m i hi).1
  refine ⟨integrable_finsetSum _ f,?_⟩
  unfold fourth
  rw [integral_finsetSum _ f]
  exact Finset.sum_le_sum fun _ hi => (m _ hi).2

lemma margin {x : Vec d} {δ B : ℝ} (h : Walls G I L α) (hx : x ∈ G.support)
    (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hm : fourth I L x ≤ B) (small : B*δ^40 < 1) :
    ∀ i ∈ I, δ < 1-‖L i x‖ := by
  intro i hi
  by_contra! le
  have p := sub_pos.mpr ((h.legal i hi).interior x hx)
  have t := (Finset.single_le_sum (f := fun j => wallH (L j x)^4) (fun _ _ => by positivity)
    hi).trans hm
  rw [wallH,ite_eq_left (by linarith [hd.2] : 1/4 ≤ ‖L i x‖),inv_pow,← pow_mul] at t
  have g : 0 ≤ B := le_trans (by positivity) t
  have d := (inv_le_iff_one_le_mul₀ (pow_pos p 40)).mp t
  exact small.not_ge (d.trans (by gcongr))

variable {V : Finset Lattice} {u : Lattice → ι → ℝ} {s : ι → ℝ}

def total (I : Finset ι) (L : ι → Vec d → E) (s : ι → ℝ)
    (V : Finset Lattice) (u : Lattice → ι → ℝ) (x : Vec d) :=
  fourth I L x + ∑ v ∈ V, column I L (u v) s x ^ 4

theorem select (mt : MidpointTransport) (h : Walls G I L α)
    (hw : ∀ v ∈ V, ∀ i ∈ I, 0 ≤ u v i)
    {δ B : ℝ} (hb : 0 < B) (hd : δ ∈ Ioc (0:ℝ) (1/2)) (small : B*δ^40 < 1)
    (budget : (∑ i ∈ I, wallConstant*Real.exp (-α i/32)) +
      (∑ v ∈ V, columnCost I (u v) s α) ≤ B/4)
    {pos : Set (Vec d)} (mp : MeasurableSet pos) (mass : 3/4 ≤ G.P.real pos) :
    ∃ A : Set (Vec d), MeasurableSet A ∧ 1/2 ≤ G.P.real A ∧
      ∀ x ∈ A, x ∈ G.support ∧ x ∈ pos ∧
        (∀ i ∈ I, δ < 1-‖L i x‖) ∧ (∑ v ∈ V, column I L (u v) s x ^ 4) ≤ B := by
  let f := total I L s V u
  have m (v) (hv : v ∈ V) := column_moment mt h (hw _ hv) s
  have fm : Measurable f := (fourth_meas h).add (Finset.measurable_fun_sum _ fun v _ =>
    (column_meas h (u v) s).pow_const 4)
  have i := fun v hv => (m v hv).1
  obtain ⟨j,e⟩ := fourth_moment mt h
  have k : Integrable f G.P := j.add (integrable_finsetSum V i)
  have nn (z) : 0 ≤ f z := by unfold f total fourth; positivity
  have bound : (∫ z, f z ∂G.P) ≤ B/4 := by
    unfold f total
    rw [integral_add j (integrable_finsetSum V i),integral_finsetSum V i]
    exact (add_le_add e (Finset.sum_le_sum fun _ hv => (m _ hv).2)).trans budget
  have mk := (mul_meas_ge_le_integral_of_nonneg (.of_forall nn) k B).trans bound
  have le : G.P.real {z | B ≤ f z} ≤ 1/4 :=
    le_of_mul_le_mul_left (mk.trans_eq (by ring)) hb
  let A := G.support ∩ (pos ∩ {z | B ≤ f z}ᶜ)
  have ma : MeasurableSet A := G.sm.inter (mp.inter (measurableSet_le measurable_const fm).compl)
  refine ⟨A,ma,?_,?_⟩
  · have lt : G.P.real (pos ∩ {z | B ≤ f z}ᶜ)ᶜ ≤ 1/2 := by
      rw [compl_inter,compl_compl]
      refine (measureReal_union_le _ _).trans ?_
      rw [probReal_compl_eq_one_sub mp]
      linarith
    have t : G.P.real G.supportᶜ = 0 := by
      rw [measureReal_eq_zero_iff]
      exact G.feasible
    have w : G.P.real Aᶜ ≤ 1/2 := by
      rw [show A = _ from rfl,compl_inter]
      exact (measureReal_union_le _ _).trans (by linarith)
    rw [probReal_compl_eq_one_sub ma] at w
    linarith
  rintro x ⟨hx,hp,hf⟩
  have e : fourth I L x + ∑ v ∈ V, column I L (u v) s x ^ 4 < B := lt_of_not_ge hf
  refine ⟨hx,hp,margin h hx hd ?_ small,?_⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans e.le
  exact (le_add_of_nonneg_left (by unfold fourth; positivity)).trans e.le

end Orient.Swap.Str
