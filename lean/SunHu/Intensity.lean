import SunHu.Paired

/-! First and factorial-second intensity tests for §9.3. Only product
tests in a root and a displacement are used. Pair sums are ordered.
The analytic input about changes of variables contains no smallness
bound on entropy or on the two logarithms. -/
open LJ LJ.Local MeasureTheory Filter Real Finset
noncomputable section
namespace SunHu.Cutoff

def slope (r : ℝ) (n : ℕ) (v x : Plane) :=
  if r < ‖x‖ ∧ ‖x‖ < radius r n then
    -Inner.inner ℝ x v/(‖x‖*‖x‖*den n)
  else 0

def jac (r : ℝ) (n : ℕ) (v x : Plane) :=
  log (1+slope r n v x) + log (1-slope r n v x)

theorem jac_cost {r : ℝ} {n : ℕ} {v : Plane} (hr : 0 < r) (hn : 0 < n)
    (h : 2*‖v‖ ≤ r*den n) (x : Plane) :
    |jac r n v x| ≤ 2*‖v‖^2*majorant r n x := by
  have p := dp hn
  by_cases e : r < ‖x‖ ∧ ‖x‖ < radius r n
  · have a := hr.trans e.1
    have f : |slope r n v x| ≤ ‖v‖/(‖x‖*den n) := by
      rw [slope,ite_eq_left e,abs_div,abs_neg,abs_of_pos (by positivity : 0 < ‖x‖*‖x‖*den n)]
      apply (div_le_div_of_nonneg_right (abs_real_inner_le_norm x v)
        (by positivity : 0 ≤ ‖x‖*‖x‖*den n)).trans
      exact le_of_eq (by field_simp)
    have b : |slope r n v x| ≤ 1/2 := f.trans
      ((div_le_iff₀ (by positivity)).mpr (by
        linarith [mul_le_mul_of_nonneg_right e.1.le p.le]))
    apply (log_pair b).trans
    have c := pow_le_pow_left₀ (abs_nonneg _) f 2
    rw [sq_abs,div_pow,mul_pow] at c
    have j := ann_cover hr hn x e.2.le
    rw [max_eq_left e.1.le] at j
    unfold majorant
    rw [←mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left c zero_le_two).trans
    rw [←mul_div_assoc,←div_div,div_le_div_iff_of_pos_right (sq_pos_of_pos p)]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left j (by positivity)
  · have g : jac r n v x = 0 := by simp [jac,slope,e]
    rw [g,abs_zero]
    exact mul_nonneg (by positivity) (majorant_nn _ _ _)

def rooted (f g : Plane → ℝ) (X : Config) (z : X.1 × X.1) :=
  f z.1.val * g (z.1.val - z.2.val)

/-- Integrated version of the two bounds in §9.2. Diagonal terms
are excluded by the condition g(0)=0. -/
def Intensity (P : Measure Config) (p : Powers) (β : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ f g : Plane → ℝ, Measurable f → Measurable g →
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → g 0 = 0 → Integrable f →
    Integrable (fun z => g z * exp (-β*p.potential ‖z‖)) →
    ∃ a b : Config → ℝ, Integrable a P ∧ Integrable b P ∧
      (∀ᵐ X ∂P, HasSum (fun x : X.1 => f x.val) (a X) ∧
        HasSum (rooted f g X) (b X)) ∧
      (∫ X, a X ∂P) ≤ A*(∫ x, f x) ∧
      (∫ X, b X ∂P) ≤ A*(∫ x, f x)*(∫ z, g z * exp (-β*p.potential ‖z‖))

def jacSum (r : ℝ) (n : ℕ) (v : Plane) (X : Config) :=
  ∑' x : X.1, jac r n v x.val
def pairSum (p : Powers) (r : ℝ) (n : ℕ) (v : Plane) (X : Config) :=
  ∑' z : X.1 × X.1, deltaV p r n v z.1.val z.2.val

def ChangeFormula (P : Measure Config) (p : Powers) (β : ℝ) : Prop :=
  ∀ r : ℝ, ∀ hr : 0 < r, ∀ v : Plane, ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n,
    ∃ f g : Config → ℝ, Ratio P hr hn (-v) f ∧ Ratio P hr hn v g ∧
      ∀ᵐ X ∂P, log (f X)+log (g X) = jacSum r n v X - β/2 * pairSum p r n v X

theorem dominated {ι : Type*} {f g : ι → ℝ} {a : ℝ} (h : HasSum g a)
    (b : ∀ i, |f i| ≤ g i) : Summable f ∧ |∑' i, f i| ≤ a := by
  have w : Summable (fun i => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) b h.summable
  refine ⟨summable_norm_iff.mp w,?_⟩
  rw [←Real.norm_eq_abs,←h.tsum_eq]
  exact (norm_tsum_le_tsum_norm w).trans (w.tsum_le_tsum b h.summable)




theorem total_pair (p : Powers) (v : Plane) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (r : ℝ) (n : ℕ), 0 < r → 0 < n → 4*‖v‖ ≤ r*den n →
      ∀ (X : Config) (b : ℝ), HasSum (rooted (majorant r n) (weight p) X) b →
      Summable (fun z : X.1 × X.1 => deltaV p r n v z.1.val z.2.val) ∧
      |pairSum p r n v X| ≤ C*b := by
  obtain ⟨K,hK,k⟩ := pair_cost p v
  refine ⟨2*K,by positivity,?_⟩
  intro r n hr hn h X b g
  have z := (Equiv.prodComm X.1 X.1).hasSum_iff.mpr g
  rw [show 2*K*b = K*(b+b) by ring]
  apply dominated ((g.add z).mul_left K)
  rintro ⟨⟨x,xm⟩,⟨y,ym⟩⟩
  dsimp only [rooted,Function.comp_apply,Equiv.prodComm_apply,Prod.swap_prod_mk]
  by_cases e : x = y
  · subst y
    simp only [deltaV,second,sub_self,zero_smul,add_zero,weight]
    rw [show p.potential ‖(0:Plane)‖ + p.potential ‖(0:Plane)‖ -
        2*p.potential ‖(0:Plane)‖ = 0 by ring,abs_zero]
    exact mul_nonneg hK (add_nonneg
      (mul_nonneg (majorant_nn _ _ _) (by positivity))
      (mul_nonneg (majorant_nn _ _ _) (by positivity)))
  · apply (k r n hr hn h x y e).trans
    unfold weight
    rw [norm_sub_rev y x]
    exact le_of_eq (by ring)

theorem majorant_meas (r : ℝ) (n : ℕ) : Measurable (majorant r n) :=
  (Finset.measurable_sum (range n) (f:=ann r)
    (fun _ _ => measurable_const.indicator measurableSet_closedBall)).div_const _

def Weighted (P : Measure Config) (p : Powers) :=
  ∃ A B : ℝ, ∀ (r : ℝ) (n : ℕ),
    ∃ a b : Config → ℝ, Integrable a P ∧ Integrable b P ∧
      (∀ᵐ X ∂P, HasSum (fun x : X.1 => majorant r n x.val) (a X) ∧
        HasSum (rooted (majorant r n) (weight p) X) (b X)) ∧
      (∫ X, a X ∂P) ≤ A*(∫ x, majorant r n x) ∧
      (∫ X, b X ∂P) ≤ B*(∫ x, majorant r n x)

theorem Intensity.weighted {p : Powers} {β : ℝ} {P : Measure Config} (hb : 0 < β)
    (hi : Intensity P p β) : Weighted P p := by
  obtain ⟨A,_,test⟩ := hi
  refine ⟨A,A*(∫ z, weight p z * exp (-β*p.potential ‖z‖)),?_⟩
  intro r n
  have hz : weight p 0 = 0 := by
    simp [weight,zero_rpow (neg_ne_zero.mpr p.m_pos.ne'),
      zero_rpow (neg_ne_zero.mpr p.n_pos.ne')]
  obtain ⟨U,V,m,l,w,hu,hv⟩ := test (majorant r n) (weight p) (majorant_meas r n)
    (by unfold weight; fun_prop) (majorant_nn _ _) (fun _ => by unfold weight; positivity)
    hz (majorant_int _ _) (weight_integrable p hb)
  exact ⟨U,V,m,l,w,hu,hv.trans (le_of_eq (by ring))⟩

theorem estimate {p : Powers} {β : ℝ} {P : Measure Config} (hb : 0 < β)
    (hi : Weighted P p) (hc : ChangeFormula P p β) : Estimate P := by
  obtain ⟨A,B,test⟩ := hi
  intro r hr v
  obtain ⟨K,hk,k⟩ := total_pair p v
  refine ⟨2*‖v‖^2*A+β/2*K*B,?_⟩
  filter_upwards [hc r hr v,small hr ((2:ℝ) • v)] with n t s
  obtain ⟨hn,f,g,a,b,e⟩ := t
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two] at s
  have sm : 2*‖v‖ ≤ r*den n := by linarith [norm_nonneg v]
  obtain ⟨U,V,m,l,w,hu,hv⟩ := test r n
  let J := 2*‖v‖^2
  let L := β/2*K
  let F := fun X => |log (f X)+log (g X)|
  have bound : ∀ᵐ X ∂P, F X ≤ J*U X + L*V X := by
    filter_upwards [e,w] with X he hw
    have fj : |jacSum r n v X| ≤ J*U X :=
      (dominated (hw.1.mul_left J) (f:=fun x : X.1 => jac r n v x.val) (fun x => jac_cost hr hn sm _)).2
    have fv := k r n hr hn (by linarith) X _ hw.2
    unfold F
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (half_pos hb)]
    exact add_le_add fj (by unfold L; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left fv.2 (by positivity))
  have ix := m.const_mul J
  have iy := l.const_mul L
  have integr : Integrable (fun X => J*U X+L*V X) P := ix.add iy
  have mf : AEMeasurable F P :=
    (a.1.aemeasurable.log.add b.1.aemeasurable.log).norm
  have i : Integrable F P := integr.mono' mf.aestronglyMeasurable (by
    filter_upwards [bound] with X h
    simpa only [F,Real.norm_eq_abs,abs_abs] using h)
  refine ⟨hn,f,g,a,b,i,(integral_mono_ae i integr bound).trans ?_⟩
  rw [integral_add ix iy,integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hu (by unfold J; positivity))
    (mul_le_mul_of_nonneg_left hv (by unfold L; positivity))).trans
  unfold J L
  exact le_of_eq (by ring)

end SunHu.Cutoff

