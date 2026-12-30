import Order.FactorActivity
import Order.GridJet

/-! A separate weight for the column at which the rejection is detected.
The rest of the external field is independent of that column. -/
noncomputable section
open Filter LJ Finset
open scoped Classical
namespace Orient.Thin.Cluster
variable {k : ℕ} {L : Grid k} {i : Fin k} {A : Finset (Fin k)}

lemma column_nonempty (h : i ∈ touched (L.map Prod.fst)) : column L i ≠ [] := by
  simp only [touched,List.mem_toFinset,List.mem_map] at h
  obtain ⟨u,⟨v,hv,rfl⟩,e⟩ := h
  exact List.ne_nil_of_mem (show v ∈ column L i from
    List.mem_filter.mpr ⟨hv,decide_eq_true e⟩)

lemma column_same (L : Grid k) (i : Fin k) : ∀ q ∈ column L i, q.1.1 = i :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

lemma column_radius (L : Grid k) (i : Fin k) : radius (column L i) ≤ radius L :=
  ((show (column L i).Sublist L from List.filter_sublist).map (fun q => ‖shift q‖)).sum_le_sum
    (by intro a h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact norm_nonneg _)

lemma delta_const_mul (L : Grid k) (f : SectorFn k) (c : ℝ) (x : Args k) :
    delta L (fun z B => c * f z B) x A = c * delta L f x A := by
  induction L generalizing f with
  | nil => rfl
  | cons q l ih =>
    rw [delta,delta,← ih]
    congr 1
    funext z B
    simp only [endpoints,← mul_sub,mul_div_assoc]

lemma column_gap {f g : Plane → ℝ} {x : Args k} (hi : i ∈ touched (L.map Prod.fst))
    (hs : L.length ≤ 7) (hf : ContDiff ℝ 7 (fun z => f z-g z)) (b : ℝ) (hb : 0 ≤ b)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : Plane, ‖z-x i‖ ≤ radius L → ∀ r : ℕ, r ≤ 7 →
      b * ‖iteratedFDeriv ℝ r (fun u => f u-g u) z‖ ≤ M) :
    |b * (columnValue L x A i f - columnValue L x A i g)| ≤ M := by
  let F : Plane → ℝ := fun z => f z - g z
  have eq : (fun z B => b * (coordinate i f z B - coordinate i g z B)) =
      fun z B => if i ∈ B then (b • F) (z i) else 0 := by
    funext z B
    by_cases e : i ∈ B <;> simp [e,coordinate,F]
  rw [columnValue,columnValue,← delta_sub,← delta_const_mul,eq]
  have h₀ : |(b • F) (x i) - 0| ≤ M := by
    have h' := h (x i) (by simpa using radius_nonneg L) 0 (by decide)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h'
    simpa only [sub_zero,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hb] using h'
  have le : (column L i).length ≤ L.length :=
    (show (column L i).Sublist L from List.filter_sublist).length_le
  refine column_bound i _ _ (column_same L i) (column_nonempty hi) (le.trans hs)
    (hf.const_smul b) hM _ h₀ ?_
  intro z hz r _ hr
  have hd : ContDiffAt ℝ r F z := (hf.of_le (by exact_mod_cast hr)).contDiffAt
  change ‖iteratedFDeriv ℝ r (b • F) z‖ ≤ M
  rw [iteratedFDeriv_const_smul_apply hd,norm_smul,Real.norm_of_nonneg hb]
  exact h z (hz.trans (column_radius _ _)) r hr

lemma k6_close (p : Period) {z u y : Plane} (h : ‖z-u‖ ≤ 1/4) :
    K6 p z y ≤ 64 * K6 p u y := by
  have h₁ := d_bound p u y z y
  rw [sub_sub_sub_cancel_right,norm_sub_rev] at h₁
  have h₂ := d_nonneg p z y
  have h₃ := d_nonneg p u y
  rw [K6,K6,← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,
    div_le_iff₀ (by positivity)]
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 1+d p u y)
    (show 1+d p u y ≤ 2*(1+d p z y) by linarith) 6
  simpa only [mul_pow,show (2:ℝ)^6 = 64 by norm_num] using e

lemma site_update {z x : Args k} {a : Plane} {R : ℝ}
    (h : ‖z-x‖+radius L ≤ R) (ha : ‖a-z i‖ ≤ radius L) :
    ‖Function.update z i a - x‖ ≤ R := by
  have hn := radius_nonneg L
  apply (pi_norm_le_iff_of_nonneg (by linarith [norm_nonneg (z-x)] : 0 ≤ R)).mpr
  intro j
  have k : ‖z j - x j‖ ≤ ‖z-x‖ := norm_le_pi_norm (z-x) j
  by_cases e : j = i
  · subst j
    rw [Pi.sub_apply, Function.update_self]
    exact (norm_sub_le_norm_sub_add_norm_sub a (z i) (x i)).trans (by linarith)
  rw [Pi.sub_apply,Function.update_of_ne e]
  linarith

lemma external_update (w : Window) (β : ℝ) (p : Period) (z : Args k) (a y : Plane)
    (hi : i ∉ A) :
    external w β p (Function.update z i a) A y = external w β p z A y :=
  prod_congr rfl fun _ h => by rw [Function.update_of_ne (ne_of_mem_of_not_mem h hi)]

end Orient.Thin.Cluster
