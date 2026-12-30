import Orient.Thin.Envelope
import Orient.Thin.Order

/-! A multiplicative test controlling both the attractive field of a
point and the event that some rejected point lies within distance one. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

structure FieldTest (w : Window) (p : Period) (β b : ℝ) (a : Plane) (g : Plane → ℝ)
    : Prop extends Test p g where
  budget : Real.exp (-b) * (∫ y in p.domain, g y) ≤ Real.exp (-β)
  near : ∀ y, d p a y < 1 → 1 ≤ g y
  field : ∀ y, Real.exp (-β * fullSum w.m w.n p (a-y)) ≤ 1+g y

lemma exp_mul_le {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) :
    Real.exp x ≤ 1 + Real.exp B * x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) hx]

lemma field_tests (w : Window) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ {p : Period}, 4 < p.L → ∀ {β : ℝ}, 1 ≤ β → ∀ a, ∃ g, FieldTest w p β (M*β) a g := by
  have hn : 2 < w.n := by linarith [w.hn]
  obtain ⟨D,hD,hV,_⟩ := V_bounds hn w.hm
  obtain ⟨K,hK,h⟩ := envelope_bound hn
  let I := ∫ y, kd w.n y
  have hI : 0 ≤ I := integral_nonneg fun _ => (kd_pos _ _).le
  let B := D*K+D+2^w.n
  have h2 : 0 < (2:ℝ)^w.n := by positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B+I+1,by linarith,fun {p} hp {β} hb a => ?_⟩
  have hb0 : 0 < β := by linarith
  let g := fun y => Real.exp (B*β) * envelope w.n p (a-y)
  obtain ⟨he,heI⟩ := envelope_test hp hn a
  have hg : Test p g := ⟨he.meas.const_mul _,fun y =>
    mul_nonneg (Real.exp_pos _).le (he.nonneg _),he.int.const_mul _⟩
  refine ⟨g,hg,?_,?_,?_⟩
  · unfold g
    rw [integral_const_mul,heI,← mul_assoc,← Real.exp_add]
    have hi : I ≤ Real.exp (I*β) :=
      (le_mul_of_one_le_right hI hb).trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _))
    refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  · intro y hy
    refine (envelope_near hp hn hy).trans (mul_le_mul_of_nonneg_right ?_ (he.nonneg y))
    have h1 : (2:ℝ)^w.n ≤ B := le_add_of_nonneg_left (by positivity)
    exact (h1.trans (le_mul_of_one_le_right hB.le hb)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  · intro y
    let z := envelope w.n p (a-y)
    have hz : 0 ≤ z := he.nonneg y
    have hzK := h p hp (a-y)
    have hn' := full_lower hp hn w.hm hV (a-y)
    have h1 : -β * fullSum w.m w.n p (a-y) ≤ β*D*z := by
      unfold z; linarith [mul_le_mul_of_nonneg_left hn' hb0.le]
    have h2' : β*D*z ≤ β*D*K := mul_le_mul_of_nonneg_left hzK (by positivity)
    refine (Real.exp_le_exp.mpr h1).trans ((exp_mul_le (by positivity) h2').trans ?_)
    unfold g
    rw [← mul_assoc]
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ hz) _
    have h3 : β*D ≤ Real.exp (β*D) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    unfold B
    exact Real.exp_le_exp.mpr (by linarith [mul_pos hb0 h2])

variable {w : Window} {p : Period} {a : Plane} {g : Plane → ℝ} {β b : ℝ}

lemma FieldTest.mult_field (h : FieldTest w p β b a g) (hp : 4 < p.L) (S : Config) :
    ex (-β * wx w.m w.n (p.lift S) a) ≤ mult p (fun y => 1 + g y) S := by
  unfold ex mult
  rw [field_eq hp (by linarith [w.hn] : 2 < w.n) w.hm,Finset.mul_sum,Real.exp_sum]
  exact ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    fun y _ => h.field y)

lemma FieldTest.one_le (h : FieldTest w p β b a g) (T : Config) :
    1 ≤ mult p (fun y => 1+g y) T := by
  unfold mult
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Finset.one_le_prod₀ (fun y _ =>
    le_add_of_nonneg_right (h.nonneg y)))

lemma FieldTest.two_le (h : FieldTest w p β b a g) {T : Config}
    {y : Plane} (hy : y ∈ sites p T) (hd : d p a y < 1) :
    2 ≤ mult p (fun z => 1+g z) T := by
  unfold mult
  rw [← Finset.mul_prod_erase _ _ hy]
  conv_lhs => rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 2 ≤ 1 + g y := by linarith [h.near y hd]
  exact h1.trans (le_mul_of_one_le_right (by linarith) (Finset.one_le_prod₀
    fun z _ => le_add_of_nonneg_right (h.nonneg z)))

end Orient.Thin
