import Orient.Thin.Span

/-! Integration at a vertex with specified leaves. The nearest incident
point pays for the integral. Other edges are redirected to that point. -/
noncomputable section
open MeasureTheory Finset LJ
open scoped Classical ENNReal
namespace Orient.Thin.Cluster
variable {ι : Type*} [DecidableEq ι] {p : Period} {u a b : Plane}
  {z : ι → Plane} {D : Finset ι} {i : ι}

lemma bond_meas (p : Period) {δ : Type*} [MeasurableSpace δ] {f g : δ → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => bond p (f x) (g x) :=
  ((K6_meas p).comp (hf.prodMk hg)).ennreal_ofReal

lemma redirect (h : d p u a ≤ d p u b) : bond p u b ≤ 64 * bond p a b := by
  have hd := d_triangle p a u b
  rw [d_symm p a u] at hd
  have h1 := d_nonneg p u b
  have h2 := d_nonneg p a b
  rw [bond,bond,← ENNReal.ofReal_ofNat 64,← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [K6,K6,← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),
    mul_comm _ 64,show (64 : ℝ) = 2^6 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

def rays (p : Period) (z : ι → Plane) (D : Finset ι) (u : Plane) :=
  ∏ j ∈ D, bond p u (z j)

def starPrice (p : Period) (z : ι → Plane) (D : Finset ι) (i : ι) :=
  rays p z (D.erase i) (z i)

def starCost (r : ℕ) : ℝ≥0∞ := 64^r * ENNReal.ofReal cost

lemma starCost_mono {r s : ℕ} (h : r ≤ s) : starCost r ≤ starCost s :=
  mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 64) h) _

omit [DecidableEq ι] in
lemma rays_redirect (h : ∀ j ∈ D, d p u a ≤ d p u (z j)) :
    rays p z D u ≤ 64^D.card * rays p z D a := by
  refine (Finset.prod_le_prod (fun j hj => redirect (h j hj))).trans ?_
  rw [prod_mul_distrib,prod_const]; exact le_rfl

lemma star_nearest (hi : i ∈ D) (h : ∀ j ∈ D, d p u (z i) ≤ d p u (z j)) :
    rays p z D u ≤ 64^(D.erase i).card * (bond p u (z i) * starPrice p z D i) := by
  unfold rays
  rw [← mul_prod_erase _ _ hi,mul_left_comm (64^_)]
  exact mul_le_mul_right (rays_redirect (fun _ hj => h _ (mem_erase.mp hj).2)) _

lemma integrate_star (hp : 4 < p.L) (hd : D.Nonempty) (z : ι → Plane) :
    (∫⁻ u, rays p z D u ∂row p) ≤ starCost D.card * ∑ i ∈ D, starPrice p z D i := by
  let F := fun i u => bond p u (z i) * starPrice p z D i
  have hm (i) : Measurable (F i) :=
    (bond_meas p measurable_id measurable_const).mul_const _
  have h (u) : rays p z D u ≤ 64^D.card * ∑ i ∈ D, F i u := by
    obtain ⟨i,hi,h⟩ := D.exists_min_image (fun j => d p u (z j)) hd
    exact (star_nearest hi h).trans (mul_le_mul'
      (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 64) card_erase_le)
      (single_le_sum (f := fun j => F j u) (fun _ _ => zero_le) hi))
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul _ (measurable_fun_sum D fun i _ => hm i),
    lintegral_finsetSum D (fun i _ => hm i),starCost,mul_assoc,mul_sum D _ (ENNReal.ofReal cost)]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  unfold F
  rw [lintegral_mul_const _ (f := fun u => bond p u (z i)) (bond_meas p measurable_id measurable_const)]
  exact mul_le_mul_left (row_bound hp _) _

lemma star_with_parent (hp : 4 < p.L) (D : Finset ι) (z : ι → Plane) (a : Plane) :
    (∫⁻ u, bond p u a * rays p z D u ∂row p) ≤ starCost D.card *
      (rays p z D a + ∑ i ∈ D, starPrice p z D i * bond p a (z i)) := by
  let F := fun i u => bond p u (z i) * (starPrice p z D i * bond p a (z i))
  let G := fun u => bond p u a * rays p z D a
  have hm (i) : Measurable (F i) :=
    (bond_meas p measurable_id measurable_const).mul_const _
  have mg : Measurable G := (bond_meas p measurable_id measurable_const).mul_const _
  have h (u) : bond p u a * rays p z D u ≤ 64^D.card * (G u + ∑ i ∈ D, F i u) := by
    by_cases he : ∀ i ∈ D, d p u a ≤ d p u (z i)
    · refine (mul_le_mul_right (rays_redirect he) _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_right le_self_add _
    push Not at he
    obtain ⟨j,hj,hj'⟩ := he
    obtain ⟨i,hi,hmin⟩ := D.exists_min_image (fun j => d p u (z j)) ⟨j,hj⟩
    have h1 := redirect ((hmin j hj).trans hj'.le)
    rw [bond_symm p (z i) a] at h1
    refine (mul_le_mul' h1 (star_nearest hi hmin)).trans ?_
    refine le_trans (b := 64^D.card * F i u) ?_ (mul_le_mul_right (le_add_of_nonneg_of_le
      zero_le (single_le_sum (f := fun j => F j u) (fun _ _ => zero_le) hi)) _)
    rw [← card_erase_add_one hi,pow_succ]
    unfold F
    exact le_of_eq (by ac_rfl)
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul _ (f := fun u => G u + ∑ i ∈ D, F i u)
      (mg.add (measurable_fun_sum D fun i _ => hm i)),
    lintegral_add_left mg,lintegral_finsetSum D (fun i _ => hm i),starCost,
    mul_assoc,mul_add (ENNReal.ofReal cost),mul_sum D _ (ENNReal.ofReal cost)]
  refine mul_le_mul_right (add_le_add ?_ (sum_le_sum fun i _ => ?_)) _
  · unfold G
    rw [lintegral_mul_const _ (f := fun u => bond p u a) (bond_meas p measurable_id measurable_const)]
    exact mul_le_mul_left (row_bound hp _) _
  · unfold F
    rw [lintegral_mul_const _ (f := fun u => bond p u (z i)) (bond_meas p measurable_id measurable_const)]
    exact mul_le_mul_left (row_bound hp _) _

lemma star_span (hi : i ∈ D) (p : Period) (z : ι → Plane) : Span p z D (starPrice p z D i) := by
  have h := (Span.single (p := p) (z := z) i).star (B := D.erase i) (mem_singleton_self _)
    (by simp)
  rw [union_comm,singleton_union,insert_erase hi,mul_one] at h
  simp only [starPrice,rays,bond_symm p (z i)]
  exact h

end Orient.Thin.Cluster
