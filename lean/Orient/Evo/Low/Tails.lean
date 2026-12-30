import Orient.Evo.Low.Images

/-! A summable third-power majorant is enough here: the period is at least
of order β², so the β M² prefactor still leaves an error tending to zero. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

def decay (v : Nonzero) := (‖Rigid.T v.val‖^3)⁻¹
def series3 := ∑' v, decay v

lemma summable3 : Summable decay := by
  refine (Gen.summable_Z (by norm_num : (2:ℝ) < 3)).congr fun v => ?_
  rw [Real.rpow_neg (norm_nonneg _)]
  norm_cast

lemma small3 : 0 ≤ series3 := tsum_nonneg fun v => by unfold decay; positivity

lemma mem_offsets {d : ℝ} {v : Lattice} :
    v ∈ offsets d ↔ v ≠ 0 ∧ ‖Rigid.T v‖ ≤ d := by
  rw [offsets,Finset.mem_filter,Finset.mem_erase]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have t := (coords v).trans ((mul_le_mul_of_nonneg_left h.2
    (by norm_num : (0:ℝ) ≤ 2)).trans (Nat.le_ceil (2*d)))
  have d₁ := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans t)
  have d₂ := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans t)
  rw [Concrete.box,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact_mod_cast And.intro d₁ d₂

def sixth (w : Window) (η : ℝ) :=
  (w.n*η^(-w.m) + w.m*η^(-w.n))/(w.m-w.n)

lemma sixth_pos (w : Window) {η : ℝ} (hη : 0 < η) : 0 < sixth w η := by
  have n : 0 < w.n := by linarith [w.hn]
  have m := n.trans w.hm
  have d := sub_pos.mpr w.hm
  unfold sixth
  positivity

lemma sixth_le (w : Window) {η d : ℝ} (hη : 0 < η) (v : Nonzero)
    (hd : η*‖Rigid.T v.val‖ ≤ d) : |Gen.V w.m w.n d| ≤ sixth w η * decay v * decay v := by
  let x := ‖Rigid.T v.val‖
  have one : 1 ≤ x := norm_one _ v.property
  have p : 0 < x := by linarith
  have l : 0 < d := lt_of_lt_of_le (mul_pos hη p) hd
  have n : 0 < w.n := by linarith [w.hn]
  have m := n.trans w.hm
  have a (r : ℝ) (h : 6 ≤ r) : d^(-r) ≤ η^(-r)*decay v*decay v := by
    have t := Real.rpow_le_rpow_of_nonpos (mul_pos hη p) hd (show -r ≤ 0 by linarith)
    rw [Real.mul_rpow hη.le p.le] at t
    rw [mul_assoc]
    refine t.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    change x^(-r) ≤ (x^3)⁻¹ * (x^3)⁻¹
    rw [← mul_inv,← pow_add,← Real.rpow_natCast,← Real.rpow_neg p.le]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num; linarith)
  rw [Gen.V,abs_div,abs_of_pos (sub_pos.mpr w.hm),sixth,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr w.hm).le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < w.n*d^(-w.m)),
    abs_of_pos (by positivity : 0 < w.m*d^(-w.n))]
  linarith [mul_le_mul_of_nonneg_left (a w.m (w.hn.trans w.hm.le)) n.le,
    mul_le_mul_of_nonneg_left (a w.n w.hn) m.le]

lemma decay_small (v : Nonzero) : decay v ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (norm_one _ v.property))

lemma tail_majorant {M : ℕ} (h : 0 < M) (v : Nonzero)
    (hv : v.val ∉ offsets (M/4:ℝ)) : decay v ≤ 64/(M:ℝ)^3 := by
  have d : (M:ℝ)/4 < ‖Rigid.T v.val‖ :=
    lt_of_not_ge fun t => hv (mem_offsets.mpr ⟨v.property,t⟩)
  exact (inv_anti₀ (by positivity : 0 < ((M:ℝ)/4)^3)
    (pow_le_pow_left₀ (by positivity) d.le 3)).trans_eq (by field_simp; ring)

lemma cut_compare {M : ℕ} (h : 0 < M) {f : Lattice → ℝ} {C : ℝ} (cn : 0 ≤ C)
    (b : ∀ v : Nonzero, |f v.val| ≤ C * decay v * decay v) :
    ∑' v : Nonzero, f v.val ≤
      ∑ v ∈ offsets (M/4:ℝ), f v + C * (64/(M:ℝ)^3) * series3 := by
  let I := offsets (M/4:ℝ)
  let g := fun v : Nonzero => if v.val ∈ I then f v.val else 0
  have a : Summable (fun v : Nonzero => f v.val) := by
    apply Summable.of_norm_bounded (summable3.mul_left C)
    intro v
    rw [Real.norm_eq_abs]
    have d : 0 ≤ C * decay v := mul_nonneg cn (by unfold decay; positivity)
    exact (b v).trans (mul_le_of_le_one_right d (decay_small v))
  let J : Finset Nonzero := I.attach.image fun v => ⟨v.val,(mem_offsets.mp v.property).1⟩
  have mem (v : Nonzero) : v ∈ J ↔ v.val ∈ I := by
    simp only [J,Finset.mem_image,Finset.mem_attach,true_and,Subtype.ext_iff]
    exact ⟨fun ⟨k,hk⟩ => hk ▸ k.property,fun hv => ⟨⟨_,hv⟩,rfl⟩⟩
  have z (v : Nonzero) (hv : v ∉ J) : g v = 0 := ite_eq_right (mt (mem v).mpr hv)
  have s : Summable g := summable_of_ne_finset_zero z
  have eq : ∑' v, g v = ∑ v ∈ I, f v := by
    rw [tsum_eq_sum z]
    unfold J
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach I f]
      exact Finset.sum_congr rfl fun v _ => ite_eq_left v.property
    exact fun v _ w _ e => Subtype.ext (congrArg (fun i : Nonzero => i.val) e)
  rw [← eq,series3,← tsum_mul_left,← s.tsum_add (summable3.mul_left _)]
  apply a.tsum_le_tsum _ (s.add (summable3.mul_left _))
  intro v
  have dp : 0 < decay v := by
    have d : 0 < ‖Rigid.T v.val‖ := zero_lt_one.trans_le (norm_one _ v.property)
    unfold decay
    positivity
  unfold g
  split
  · exact le_add_of_nonneg_right (by positivity)
  rename_i hv
  rw [zero_add]
  exact (le_abs_self _).trans ((b v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tail_majorant h v hv) cn) dp.le))

end Orient.Evo.Low
