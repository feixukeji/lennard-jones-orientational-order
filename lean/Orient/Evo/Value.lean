import Orient.Evo.Comparison
import Orient.Evo.Incoming

/-! A priori value estimate and comparison of solutions on the active sectors.
Exponentiation cancels the diagonal factor exactly, without a bootstrap
on the size of a local change or any spatial derivative estimates. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {V W : ℝ → Correction}

lemma solution_mono (v : Concrete.solves r j V) (hp : r.a.radius j ≤ p.L)
    (hx : r.sectorOK j p X) : MonotoneOn (fun t => V t p X) (Icc (0:ℝ) 1) :=
  increasing (d := fun t => rate r j p X t (V t))
    (fun t ht => (v.2 p hp).2.2 t ht X hx) (fun _ _ => rate_nonneg _)

lemma solution_nonneg (v : Concrete.solves r j V) (hp : r.a.radius j ≤ p.L)
    (hx : r.sectorOK j p X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ V t p X - r.U j p X := by
  rw [← v.1]
  exact sub_nonneg.mpr (solution_mono v hp hx (left_mem_Icc.mpr zero_le_one) ht ht.1)

/-- `W` can be a supersolution, including the affine barrier for the value estimate. -/
lemma exp_comparison (v : Concrete.solves r j V) (hp : r.a.radius j ≤ p.L)
    (w₀ : ∀ X, r.sectorOK j p X → r.U j p X ≤ W 0 p X)
    (wb : ∀ X, r.sectorOK j p X → ∀ t ∈ Icc (0:ℝ) 1, r.U j p X ≤ W t p X)
    {d : Cloud → ℝ → ℝ}
    (dw : ∀ X, r.sectorOK j p X → ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun u => W u p X) (d X t) (Icc 0 1) t)
    {K : ℝ} (hk : 0 ≤ K)
    (dk : ∀ X, r.sectorOK j p X → ∀ t ∈ Icc (0:ℝ) 1, d X t ≤ K)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ s : ℝ, (∀ Y, r.sectorOK j p Y → V t p Y - W t p Y ≤ s) →
      ∀ X, r.sectorOK j p X → rate r j p X t (V t) ≤ Real.exp (s-(V t p X-W t p X))*d X t) :
    ∀ X, r.sectorOK j p X → ∀ t ∈ Icc (0:ℝ) 1, V t p X ≤ W t p X := by
  let I := {X // r.sectorOK j p X}
  let f := fun x : I => fun t => Real.exp (V t p x.val - W t p x.val) - 1
  let f' := fun x : I => fun t => Real.exp (V t p x.val - W t p x.val) *
    (rate r j p x.val t (V t) - d x.val t)
  have df (x : I) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (f x) (f' x t) (Icc 0 1) t :=
    ((((v.2 p hp).2.2 t ht x x.property).sub (dw _ x.property t ht)).exp).sub_const 1
  have z (x : I) : f x 0 ≤ 0 := by
    unfold f
    rw [v.1]
    exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (w₀ _ x.property)))
  have b : ∃ B, ∀ x : I, ∀ t ∈ Icc (0:ℝ) 1, f x t ≤ B := by
    obtain ⟨M,b⟩ := (v.2 p hp).1
    refine ⟨Real.exp (M+M)-1,fun x t ht => sub_le_sub ?_ le_rfl⟩
    have a := (abs_le.mp (b 0 (left_mem_Icc.mpr zero_le_one) _ x.property)).1
    rw [v.1] at a
    exact Real.exp_le_exp.mpr (by linarith [wb _ x.property t ht,
      (abs_le.mp (b t ht _ x.property)).2])
  have step (t) (ht : t ∈ Icc (0:ℝ) 1) (S : ℝ) (hs : 0 ≤ S) (u : ∀ x : I, f x t ≤ S)
      (x : I) : f' x t ≤ K * (S - f x t) := by
    have pos : 0 < S+1 := by linarith
    have a (Y) (hy : r.sectorOK j p Y) : V t p Y - W t p Y ≤ Real.log (S+1) :=
      (Real.le_log_iff_exp_le pos).mpr (sub_le_iff_le_add.mp (u ⟨Y,hy⟩))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (dk _ x.property t ht)
      (sub_nonneg.mpr (u x)))
    unfold f' f
    have l := mul_le_mul_of_nonneg_left (h t ht _ a _ x.property)
      (Real.exp_pos (V t p x.val - W t p x.val)).le
    rw [← mul_assoc,← Real.exp_add,add_sub_cancel,Real.exp_log pos] at l
    linarith
  intro X hx t ht
  exact sub_nonpos.mp (Real.exp_le_one_iff.mp
    (sub_nonpos.mp (comparison df z b hk step ⟨X,hx⟩ t ht)))

theorem value_bound (cold : r.a.Cold) (hc : Central r j p) (hi : r.Inflow j)
    (v : Concrete.solves r j V) (hp : r.a.radius j ≤ p.L)
    (hx : r.sectorOK j p X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    V t p X - r.U j p X ∈ Icc 0 (intensity r j p * t) := by
  let b := intensity r j p
  have bp : 0 ≤ b := intensity_nonneg cold
  let F : ℝ → Correction := fun u q Y => r.U j q Y + b*u
  have df (Y) (_ : r.sectorOK j p Y) (u) (_ : u ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun s => F s p Y) b (Icc 0 1) u := by
    simpa only [F,id,mul_one] using
      ((hasDerivWithinAt_id u (Icc 0 1)).const_mul b).const_add (r.U j p Y)
  refine ⟨solution_nonneg v hp hx ht,sub_le_iff_le_add'.mpr ?_⟩
  refine exp_comparison (W := F) (d := fun _ _ => b) v hp (fun _ _ => by simp [F])
    (fun _ _ _ hu => le_add_of_nonneg_right (mul_nonneg bp hu.1)) df bp
    (fun _ _ _ _ => le_rfl) ?_ X hx t ht
  intro u hu s hs Y hy
  have l (Z) (hz : r.sectorOK j p Z) : V u p Z - r.U j p Z ≤ s + b*u := by
    specialize hs Z hz
    unfold F at hs
    linarith
  rw [show s-(V u p Y-F u p Y) = s+b*u-(V u p Y-r.U j p Y) by unfold F; ring]
  exact rate_bound cold hc hi hp hy hu l

lemma rate_upper (cold : r.a.Cold) (hc : Central r j p) (hi : r.Inflow j)
    (v : Concrete.solves r j V) (hp : r.a.radius j ≤ p.L)
    (hx : r.sectorOK j p X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    rate r j p X t (V t) ≤ Real.exp (intensity r j p) * intensity r j p := by
  have b := intensity_nonneg (r := r) (j := j) (p := p) cold
  refine (rate_bound cold hc hi hp hx ht
    (fun _ hy => (value_bound cold hc hi v hp hy ht).2)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((sub_le_self _ (solution_nonneg v hp hx ht)).trans (mul_le_of_le_one_right b ht.2))) b

/-- Integrability only of the comparison solution is required. -/
def Centres (r : Run) (j : ℕ) (p : Period) (W : ℝ → Correction) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK j p X →
    IntegrableOn (fun z => (r.incoming j p z t X [] (W t)).toReal) p.domain

lemma solution_le (cold : r.a.Cold) (hc : Central r j p) (hi : r.Inflow j)
    (v : Concrete.solves r j V) (w : Concrete.solves r j W)
    (hp : r.a.radius j ≤ p.L) (hw : Centres r j p W) :
    ∀ X, r.sectorOK j p X → ∀ t ∈ Icc (0:ℝ) 1, V t p X ≤ W t p X := by
  have b := intensity_nonneg (r := r) (j := j) (p := p) cold
  refine exp_comparison (W := W) (d := fun X t => rate r j p X t (W t)) v hp
    (fun _ _ => by rw [w.1]) (fun _ hx _ ht => sub_nonneg.mp (solution_nonneg w hp hx ht))
    (fun X hx t ht => (w.2 p hp).2.2 t ht X hx) (mul_nonneg (Real.exp_pos _).le b)
    (fun _ hx _ ht => rate_upper cold hc hi w hp hx ht) ?_
  intro t ht s hs X hx
  let c := Real.exp (s - (V t p X - W t p X))
  rw [rate,rate,← mul_div_assoc,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    ((hw t ht X hx).const_mul c)
  filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
  have fin := (incoming_bound hc hi hp hx ht hz (V := W t)
    (fun _ hy => (value_bound cold hc hi w hp hy ht).2)).trans_lt ENNReal.ofReal_lt_top
  have m := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin.ne)
    (incoming_le (z := z) (t := t) hc hx hs)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at m

theorem solution_unique (cold : r.a.Cold) (hc : Central r j p) (hi : r.Inflow j)
    (v : Concrete.solves r j V) (w : Concrete.solves r j W)
    (hp : r.a.radius j ≤ p.L) (hv : Centres r j p V) (hw : Centres r j p W)
    (hx : r.sectorOK j p X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    V t p X = W t p X :=
  le_antisymm (solution_le cold hc hi v w hp hw X hx t ht)
    (solution_le cold hc hi w v hp hv X hx t ht)

end Orient.Evo
