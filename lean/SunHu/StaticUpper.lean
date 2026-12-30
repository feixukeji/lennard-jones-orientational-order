import SunHu.StaticLower

/-! The ground reference dominates the tilted sector series at β/8.
The boundary correction is absorbed only after β has been fixed. -/
open LJ LJ.Low LJ.LowStatement MeasureTheory Filter Topology Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Thermal

def tilt (p : Powers) (β : ℝ) (X : Finset Plane) :=
  ENNReal.ofReal ((β:ℝ)^X.card) * ENNReal.ofReal (exp (-(β/8*(EF p.m p.n X-X.card*p.e))))

def weight (p : Powers) (β t : ℝ) (k : ℕ) (x : Fin k → Plane) :=
  ENNReal.ofReal (exp (log β*k-β/8*U p t x))

variable {p : Powers} {M β t L : ℝ}

theorem ground_upper (A : Pairs p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ᶠ L : ℝ in atTop,
      cI (squareBox L) (tilt p β) ≤ ENNReal.ofReal (exp (C*L^2)) := by
  let z := log 8 - thL p.m p.n p.a
  let D := rhoL p.a*max z 0 + 1
  obtain ⟨B,b,h⟩ := A.ground.upper_cfg p.n_gt p.hm p.a_pos (K₀:=|z|) A.positive
    (η:=1) one_pos
  refine ⟨|D|+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (8*B^60)] with β he
  obtain ⟨x,s,r,_⟩ := exists_b60 (show 1 ≤ B by linarith) (show B^60 ≤ β/8 by linarith)
  let R := 62*(⌈2*x^2/p.a⌉₊:ℝ)^2*log x
  let j := (⌈2*(3/2*x^2+1)/x^2⌉₊+2)^2
  have xp : 0 < x := by linarith
  have u := log_nonneg (show 1 ≤ x by linarith)
  have rp : 0 ≤ R := by unfold R; positivity
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (18*R*j)] with L lp lg
  have l := zero_lt_one.trans_le lp
  have v := h x s z le_rfl (squareBox L) (isCompact_squareBox L).isBounded
    (isCompact_squareBox L).isClosed.measurableSet (fun X => EF p.m p.n X-X.card*p.e)
    (fun X m => ⟨X,Set.inter_eq_left.mpr m,A.cfg X⟩)
  have eq : x^60*exp (thL p.m p.n p.a+z) = β := by
    rw [r,show thL p.m p.n p.a+z = log 8 by unfold z;ring,exp_log (by norm_num)]
    ring
  rw [eq,r,volume_squareBox l.le,ENNReal.toReal_ofReal (sq_nonneg _)] at v
  apply v.trans
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  obtain ⟨J,bJ,q⟩ := square_rim l
  have a : (bsq (squareBox L) (x^2):ℝ) ≤ J.card*(j:ℝ) := by
    exact_mod_cast (show bsq (squareBox L) (x^2) ≤ J.card*j from
      bsq_rim (sq_pos_of_pos xp) _ _ q)
  have d : R*bsq (squareBox L) (x^2) ≤ L^2 := by
    calc _ ≤ R*(18*L*j) := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right
              (by linarith) (Nat.cast_nonneg _))) rp
         _ ≤ L^2 := by linarith [mul_le_mul_of_nonneg_right lg l.le]
  change L^2*D + _ ≤ _
  unfold R at d
  linarith [mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg L)]

theorem ground_sector (p : Powers) (bp : 0 < β) (h : 1 ≤ t) (L : ℝ) (k : ℕ) :
    (∫⁻ x in confs (squareBox L) k, weight p β t k x) ≤
      cT (Fin k) (squareBox ((stretch p t)⁻¹*L)) (tilt p β) := by
  let d := (stretch p t)⁻¹
  have u := sp p (zero_lt_one.trans_le h)
  have a : 1 ≤ d := (one_le_inv₀ u).mpr ((stretch_le p one_pos h).trans_eq (stretch_one p))
  have dp : 0 < d := zero_lt_one.trans_le a
  let f := fun x : Fin k → Plane =>
    ENNReal.ofReal (exp (log β*k-β/8*(Gen.energy p.m p.n x-p.e*k)))
  have m : Measurable f := (measurable_const.sub (measurable_const.mul
    ((energy_meas p k).sub_const _))).exp.ennreal_ofReal
  change (∫⁻ x in confs (squareBox L) k, f (dilate d x)) ≤ _
  rw [scale_integral dp L m]
  apply (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) (Nat.cast_nonneg k))
      (log_nonneg a))))).trans
  unfold cT
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (Local.ae_injective k)] with x hx
  unfold f tilt
  rw [card_im hx,Fintype.card_fin,EF_im p.n_gt p.hm hx,sub_eq_add_neg (log β*_),
    exp_add,mul_comm (log β),exp_nat_mul,exp_log bp,ENNReal.ofReal_mul (by positivity),
    mul_comm p.e,←neg_mul]

theorem upper (A : Pairs p) (g : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ t ∈ Set.Icc 1 M, ∀ᶠ L : ℝ in atTop,
      Local.poissonInt (Local.square 0 L) (weight p β t) ≤
        ENNReal.ofReal (exp (C*L^2-L^2)) := by
  obtain ⟨D,dp,e⟩ := ground_upper A
  have v := sp p (zero_lt_one.trans_le g)
  refine ⟨D*((stretch p M)⁻¹)^2,by positivity,?_⟩
  filter_upwards [e,eventually_gt_atTop 0] with β s bp t b
  have w := sp p (zero_lt_one.trans_le b.1)
  let d := (stretch p t)⁻¹
  have a : 0 < d := inv_pos.mpr w
  filter_upwards [(tendsto_id.const_mul_atTop a).eventually s,eventually_ge_atTop 0] with L r lp
  rw [Local.poissonInt,Local.volume_square 0 lp,ENNReal.toReal_ofReal (sq_nonneg _),
    sub_eq_neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  apply mul_le_mul_right
  apply le_trans _ (r.trans ?_)
  · unfold cI
    apply ENNReal.tsum_le_tsum
    intro k
    apply mul_le_mul_right
    apply le_trans _ (ground_sector p bp b.1 L k)
    apply lintegral_mono_set
    intro x hx i
    have v := hx i (Set.mem_univ i)
    intro j
    have u := v j
    change 0 ≤ x i j ∧ x i j < (0:ℝ)+L at u
    exact ⟨u.1,by linarith [u.2]⟩
  · apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    change D*(d*L)^2 ≤ _
    rw [mul_pow,←mul_assoc]
    have u : d ≤ (stretch p M)⁻¹ :=
      inv_anti₀ v (stretch_le p (zero_lt_one.trans_le b.1) b.2)
    gcongr

end SunHu.Thermal
