import Orient.Vib.Mod.Dual

/-! Taylor comparison of one scaled wall. Pair the strength with the
unscaled argument using a weighted Young inequality. -/
noncomputable section
open MeasureTheory Filter Real Set Orient.Vib.FinVol Orient.Vib.Cpl
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod

variable {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)} {L : Vec d →L[ℝ] Vec 4}
    {s r t b c B : ℝ}

lemma moment_two (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (center : ∀ v, (∫ z, ⟪v,z⟫ ∂P) = 0) (dual : ∀ x v, ‖L v‖^2 ≤ D₂ K x v v) :
    Budget P (fun z => ‖L z‖^2) 4 := by
  have := hp.1
  have h (i : Fin 4) : Budget P (fun z => ‖L z i‖^2) 1 := by
    let f := coord L i
    have g : MemLp f 2 P := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        Orient.Couple.coord_L2 hk hp ((InnerProductSpace.toDual ℝ (Vec d)).symm f)
    have e : (∫ z, f z ∂P) = 0 := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        center ((InnerProductSpace.toDual ℝ (Vec d)).symm f)
    have u (x v) : (fderiv ℝ f x v)^2 ≤ 1 * D₂ K x v v := by
      rw [f.fderiv,one_mul]
      refine le_trans ?_ (dual x v)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L v) i) _
    have w := bl d _ hk _ hp f f.contDiff g (fun _ => 1) (integrable_const _) u (fun _ => zero_le_one)
    simp only [e,sub_zero,integral_const,probReal_univ,one_smul] at w
    simp only [Real.norm_eq_abs,sq_abs]
    exact ⟨g.integrable_sq,w⟩
  simp_rw [EuclideanSpace.norm_sq_eq]
  simpa using Budget.sum (s := Finset.univ) (fun i _ => h i)

lemma wall_taylor (hc : c ∈ Ioo (3/4:ℝ) 1)
    (h : ∀ x, deriv (deriv (Radial.cut c)) x ∈ Icc 0 B)
    (hs : 0 ≤ s) (hst : s ≤ t) (r : ℝ) (v : Vec 4) :
    penalty c (t • v) - penalty c (s • v) ≤
      (t-s)*(exp r*Radial.strength c ‖s • v‖^2 + exp (-r)*‖v‖^2) +
      (t-s)^2*(B/2*‖v‖^2) := by
  let f := Radial.cut c
  let a := s*‖v‖
  let y := (t-s)*‖v‖
  have d := Radial.smooth hc.2
  have p (z : ℝ) : -(B*y^2) ≤ D₂ (fun x => -f x) z y y := by
    have g := Line.along (d.neg.contDiffAt (x := z)) y
    have q : Line (fun t : ℝ => z + t • y) y 0 := by
      refine ⟨.of_forall fun t => (Line.affine _ _ t).differentiableAt,Line.affine _ _ _,?_⟩
      exact (hasDerivAt_const _ _).congr_of_eventuallyEq
        (.of_forall fun t => (Line.affine z y t).deriv)
    have w := ((q.comp d).scale (-1))
    simp only [zero_smul,add_zero,mul_zero,neg_one_mul] at w
    rw [g.second.unique w.second]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (h _).2 (sq_nonneg _))
  have e := support_lower d.neg a y p
  have w : fderiv ℝ (-f) a y = -(deriv f a * y) := by
    rw [fderiv_neg,neg_apply,mul_comm,
      ← show fderiv ℝ f a 1 = deriv f a from rfl,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  change -f a + fderiv ℝ (-f) a y + _ ≤ -f (a+y) at e
  rw [w,show a+y = t*‖v‖ by unfold a y; ring] at e
  have j : deriv f a ≤ Radial.strength c a := le_add_of_nonneg_right (h _).1
  have u : Radial.strength c a * ‖v‖ ≤
      exp r*Radial.strength c a^2 + exp (-r)*‖v‖^2 := by
    rw [exp_neg]
    have z := exp_pos r
    field_simp
    nlinarith only [sq_nonneg (exp r*Radial.strength c a-‖v‖),sq_nonneg ‖v‖,
      sq_nonneg (exp r*Radial.strength c a)]
  simp only [penalty,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg (hs.trans hst)]
  have j' := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right j (norm_nonneg v)).trans u) (sub_nonneg.mpr hst)
  unfold a y f at *
  linarith only [j',e]

def rate (a : Params) (c : ℝ) := c*a.b^2/18432

lemma work_budget (tr : MidpointTransport) (bl : BrascampLieb) :
    ∃ A > 0, ∀ {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}
      {L : Vec d →L[ℝ] Vec 4} {c r s : ℝ},
      SmoothEnergy K → Boltzmann K P → (∀ v, (∫ z, ⟪v,z⟫ ∂P) = 0) →
      ConvexOn ℝ univ (fun z => K z - penalty c (s • L z)) →
      c ∈ Ioo (3/4:ℝ) 1 → s ∈ Icc (0:ℝ) 1 → 1 ≤ r →
      (∀ x v, ‖L v‖^2 ≤ (1/(576*r))*D₂ K x v v) →
      Budget P (fun z => exp r*Radial.strength c ‖s • L z‖^2 + exp (-r)*‖L z‖^2)
        (A*exp (-r)) ∧ Budget P (fun z => ‖L z‖^2) 4 := by
  obtain ⟨A,hA,q⟩ := wall_moment tr bl (by decide : 2 ≠ 0)
  refine ⟨A+4,by positivity,?_⟩
  intro d K P L c r s hk hp mean cv hc hs hr h
  have pr := zero_lt_one.trans_le hr
  have u (x v) : ‖L v‖^2 ≤ D₂ K x v v := by
    obtain ⟨a,_,ha,g⟩ := hk.2
    exact (h x v).trans (mul_le_of_le_one_left
      ((mul_nonneg ha.le (sq_nonneg _)).trans (g x v).1) ((div_le_one (by positivity)).mpr
        (by linarith)))
  have g := moment_two bl hk hp mean u
  have w := q (L := s • L) hk hp mean cv hc (by positivity : 0 ≤ 1/(576*r))
    (fun x v => le_trans (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [smul_apply,norm_smul,Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2) 2) (h x v))
  refine ⟨((w.mul (exp_pos r).le).add (g.mul (exp_pos (-r)).le)).mono ?_,g⟩
  rw [mul_left_comm,← exp_add,show r + -1/(288*(1/(576*r))) = -r by field_simp; ring]
  exact le_of_eq (by ring)

end Orient.Vib.Mod
