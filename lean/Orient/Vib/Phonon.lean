import Orient.Vib.Paths
import Orient.Vib.Tail

/-! Appendix A: the complete lattice estimate at zero displacement.
In the exponent range of `Window` it holds at every radial cutoff ≥ 1.
The normalization is one half of the directed sum. -/
noncomputable section
open LJ LJ.Exp Finset
namespace Orient.Vib

namespace Crystal
variable {ι : Type} (A : Crystal ι)

def nearest := orbit A.grad e
def quadratic (m n l s : ℝ) :=
  (∑ v ∈ Concrete.offsets s, A.hessian m n l v)/2

lemma quadratic_eq {s : ℝ} (hs : 1 ≤ s) (m n l : ℝ) :
    A.quadratic m n l s = orbit (A.hessian m n l) e +
      ∑ h ∈ Finset.Ico 2 (2*⌈2*s⌉₊+1), shell (cut s (A.hessian m n l)) h := by
  have w : 1 ≤ ⌈2*s⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ⌈2*s⌉₊ by
    linarith [Nat.le_ceil (2*s)])
  rw [quadratic,sum_offsets _ _ (A.hessian_neg m n l),sum_Ico_eq_sub _ (by omega),
    sum_range_succ _ 1,sum_range_one]
  have a (F : Lattice → ℝ) : shell (cut s F) 1 = orbit F e := by
    rw [shell,sum_range_one,show side 1 0 = e by decide,orbit_cut,norm_e,ite_eq_left hs]
  have b (F : Lattice → ℝ) : shell (cut s F) 0 = 0 := by simp [shell]
  rw [a,b]; ring

variable {m n l : ℝ}

lemma far_orbit (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l) (hl' : l ≤ 1)
    (s : ℝ) {h j : ℕ} (hh : 2 ≤ h) (hj : j < h) :
    let T := orbit (cut s (A.hessian m n l)) (side h j);
    -(factor m n l*A.nearest/4)*tax h j ≤ T ∧
    T ≤ (factor m n l*(m+2)/(m-n)*A.nearest)*tax h j := by
  have hf := factor_pos hn hm hl
  have hg : 0 ≤ A.nearest := A.orbit_nn e
  have ht := tax_nn hh j
  have hb : 0 < factor m n l*(m+2)/(m-n) :=
    div_pos (mul_pos hf (by linarith)) (sub_pos.mpr hm)
  dsimp only
  rw [orbit_cut]
  split
  case isFalse =>
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) ht,
      mul_nonneg (mul_nonneg hb.le hg) ht⟩
  have w := far_side hh j
  have r : 1 ≤ ‖pt (side h j)‖ := by nlinarith [norm_nonneg (pt (side h j))]
  have hr := zero_lt_one.trans_le r
  rw [A.orbit_eq m n l hl _ hr]
  obtain ⟨a,b⟩ := A.longitudinal _ hr
  have v := A.orbit_nn (side h j)
  have d := coeff_ge w
  have k := mul_le_mul_of_nonneg_left (A.path_bound _ _ hj)
    (show 0 ≤ lossCoeff ‖pt (side h j)‖ from le_trans (by positivity) d)
  have y : lossCoeff ‖pt (side h j)‖ * orbit A.grad (side h j) ≤ tax h j*A.nearest := by
    rw [tax,mul_assoc]; exact k
  constructor
  · refine le_trans ?_ (wave_far hn hm hl hl' hr w v a b)
    linarith [mul_le_mul_of_nonneg_left y hf.le]
  · refine le_trans (wave_upper hn hm hl r v a b) ?_
    rw [mul_assoc _ A.nearest,mul_comm A.nearest]
    apply mul_le_mul_of_nonneg_left _ hb.le
    exact le_trans (by rw [div_eq_inv_mul,← one_div]; exact mul_le_mul_of_nonneg_right d v) y

theorem phonon (hn : 6 ≤ n) (hm : n < m) (hl : 0 < l) (hl' : l ≤ 1)
    {s : ℝ} (hs : 1 ≤ s) :
    factor m n l/200 * A.nearest ≤ A.quadratic m n l s ∧
      A.quadratic m n l s ≤ 2*(factor m n l*(m+2)/(m-n))*A.nearest := by
  let N := 2*⌈2*s⌉₊+1
  have hN : 3 ≤ N := by
    have : 1 ≤ ⌈2*s⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ⌈2*s⌉₊ by
      linarith [Nat.le_ceil (2*s)])
    unfold N; omega
  let S := Finset.Ico 2 N
  let T := shell (cut s (A.hessian m n l))
  let c := factor m n l*A.nearest/4
  let C := factor m n l*(m+2)/(m-n)*A.nearest
  have hf := factor_pos hn hm hl
  have hg : 0 ≤ A.nearest := A.orbit_nn e
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C :=
    mul_nonneg (div_nonneg (mul_nonneg hf.le (by linarith)) (sub_nonneg.mpr hm.le)) hg
  have tail : -c*(49/50) ≤ ∑ h ∈ S, T h := by
    refine (mul_le_mul_of_nonpos_left (tax_bound hN) (neg_nonpos.mpr hc)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro h hh
    rw [mul_sum]
    exact sum_le_sum fun j hj =>
      (A.far_orbit hn hm hl hl' s (mem_Ico.mp hh).1 (mem_range.mp hj)).1
  have top : ∑ h ∈ S, T h ≤ C*(49/50) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tax_bound hN) hC)
    rw [mul_sum]
    apply sum_le_sum
    intro h hh
    rw [mul_sum]
    exact sum_le_sum fun j hj =>
      (A.far_orbit hn hm hl hl' s (mem_Ico.mp hh).1 (mem_range.mp hj)).2
  have r : 0 < ‖pt e‖ := by simp
  obtain ⟨a,b⟩ := A.longitudinal _ r
  have low : c ≤ orbit (A.hessian m n l) e := by
    rw [A.orbit_eq m n l hl _ r,norm_e]
    exact wave_near hn hm hl hl' hg a
  have high : orbit (A.hessian m n l) e ≤ C := by
    rw [A.orbit_eq m n l hl _ r,norm_e]
    simpa only [one_pow,div_one,C,nearest] using wave_upper hn hm hl le_rfl (A.orbit_nn e) a b
  rw [A.quadratic_eq hs]
  change _ ≤ _ + ∑ h ∈ S, T h ∧ _ + ∑ h ∈ S, T h ≤ _
  unfold c at low tail
  unfold C at high top hC
  constructor <;> linarith

end Crystal

theorem phonon_uniform {m n b : ℝ} (hn : 6 ≤ n) (hm : n < m) (hb : 1 ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Set.Icc 1 b, ∀ s : ℝ, 1 ≤ s →
      ∀ {ι : Type} (A : Crystal ι),
      c*A.nearest ≤ A.quadratic m n (ell m n t) s ∧
      A.quadratic m n (ell m n t) s ≤ C*A.nearest := by
  have hn' : 2 < n := by linarith
  let f := fun t => factor m n (ell m n t)
  have p (t) (ht : t ∈ Set.Icc 1 b) : 0 < t := zero_lt_one.trans_le ht.1
  have q (t) (ht : t ∈ Set.Icc 1 b) := ell_pos hn' hm (p t ht)
  have cf : ContinuousOn f (Set.Icc 1 b) := by
    have l : ContinuousOn (ell m n) (Set.Icc 1 b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (p t ht).ne')
    exact (continuousOn_const.mul (l.rpow_const fun t ht => Or.inl (q t ht).ne')).div
      (l.pow 2) (fun t ht => (pow_pos (q t ht) _).ne')
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hb) cf
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hb) cf
  let B := fun z => 2*(f z*(m+2)/(m-n))
  have fx : 0 < f x := factor_pos hn hm (q _ hx)
  have fy : 0 < f y := factor_pos hn hm (q _ hy)
  have hd := sub_pos.mpr hm
  have ht : 0 < m+2 := by linarith
  refine ⟨f x/200,B y,by positivity,by unfold B; positivity,?_⟩
  intro t h s hs ι A
  have g : 0 ≤ A.nearest := A.orbit_nn e
  obtain ⟨a,d⟩ := A.phonon hn hm (q _ h) ((ell_le hn' hm h.1).trans
    (spacing_le_one hn' hm)) hs
  refine ⟨le_trans ?_ a,d.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hmin h) (by norm_num)) g
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hmax h) ht.le) hd.le)
      (by norm_num)) g

end Orient.Vib
