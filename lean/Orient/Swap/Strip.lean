import Orient.Stage
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! §7.3. Reduction of the smooth exchange cost to two Hessian bounds.
We use successive mean values along the indicated segments. In particular
only differentiability at the points on those segments is needed. -/
noncomputable section
open Set
namespace Orient.Swap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}

lemma mvt {f g : ℝ → ℝ} {a b : ℝ} (lt : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, f b - f a = (b-a)*g t := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g lt
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    fun t ht => h t (Ioo_subset_Icc_self ht)
  exact ⟨t,ht,by rw [e,mul_div_cancel₀ _ (sub_ne_zero.mpr lt.ne')]⟩

def Hess (G : E → ℝ) (x u v : E) := fderiv ℝ (fderiv ℝ G) x u v
def pairSum (G : E → ℝ) (x v : E) := G (x+v) + G (x-v)

lemma segment_deriv (x u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x+s • u) u t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x

private lemma mixed_mvt {x u v : E}
    (h : ∀ t ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ (fderiv ℝ G) (x+t • u)) :
    ∃ t ∈ Ioo (-1:ℝ) 1, fderiv ℝ G (x+u) v - fderiv ℝ G (x-u) v =
      2*Hess G (x+t • u) u v := by
  let f := fun t : ℝ => fderiv ℝ G (x+t • u) v
  have der (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      HasDerivAt f (Hess G (x+t • u) u v) t := by
    have e := (h t ht).hasFDerivAt.comp_hasDerivAt t (segment_deriv x u t)
    simpa only [map_zero,add_zero,zero_add] using!
      e.clm_apply (hasDerivAt_const t v)
  obtain ⟨t,ht,e⟩ := mvt (by norm_num : (-1:ℝ) < 1) der
  exact ⟨t,ht,by simpa [f,sub_eq_add_neg,one_add_one_eq_two] using e⟩

lemma attenuate {x v d : E} {B : ℝ}
    (regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1,
      let y := x+s • (v-t • d)
      DifferentiableAt ℝ G y ∧ DifferentiableAt ℝ (fderiv ℝ G) y)
    (lower : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (-1:ℝ) 1,
      -B ≤ Hess G (x+s • (v-t • d)) (v-t • d) d) :
    pairSum G x (v-d) ≤ pairSum G x v + 2*B := by
  let f := fun t : ℝ => pairSum G x (v-t • d)
  let g := fun t : ℝ => fderiv ℝ G (x-(v-t • d)) d - fderiv ℝ G (x+(v-t • d)) d
  have der (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have l : DifferentiableAt ℝ G (x+(v-t • d)) := by
      simpa using (regular t ht 1 (by constructor <;> norm_num)).1
    have r : DifferentiableAt ℝ G (x-(v-t • d)) := by
      simpa only [neg_smul,one_smul,← sub_eq_add_neg] using
        (regular t ht (-1) (by constructor <;> norm_num)).1
    have a := ((hasDerivAt_id' t).smul_const d).const_sub v
    have u := l.hasFDerivAt.comp_hasDerivAt t (a.const_add x)
    have w := r.hasFDerivAt.comp_hasDerivAt t (a.const_sub x)
    simpa only [one_smul,neg_neg,map_neg,neg_add_eq_sub] using! u.add w
  obtain ⟨t,ht,e⟩ := mvt zero_lt_one der
  obtain ⟨s,hs,l⟩ := mixed_mvt (x := x) (u := v-t • d) (v := d)
    (G := G) fun k hk => (regular t (Ioo_subset_Icc_self ht) k hk).2
  simp only [f,g,one_smul,zero_smul,sub_zero,one_mul] at e
  linarith [lower t ht s hs]

lemma change_sign {x p n : E} {B : ℝ}
    (regular : ∀ t ∈ Icc (-1:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1,
      let y := x+t • p+s • n
      DifferentiableAt ℝ G y ∧ DifferentiableAt ℝ (fderiv ℝ G) y)
    (lower : ∀ t ∈ Ioo (-1:ℝ) 1, ∀ s ∈ Ioo (-1:ℝ) 1,
      -B ≤ Hess G (x+t • p+s • n) n p) :
    pairSum G x (p-n) ≤ pairSum G x (p+n) + 4*B := by
  let f := fun t : ℝ => G (x+t • p+n) - G (x+t • p-n)
  let g := fun t : ℝ => fderiv ℝ G (x+t • p+n) p - fderiv ℝ G (x+t • p-n) p
  have der (t) (ht : t ∈ Icc (-1:ℝ) 1) : HasDerivAt f (g t) t := by
    have l : DifferentiableAt ℝ G (x+t • p+n) := by
      simpa using (regular t ht 1 (by constructor <;> norm_num)).1
    have r : DifferentiableAt ℝ G (x+t • p-n) := by
      simpa [sub_eq_add_neg] using (regular t ht (-1) (by constructor <;> norm_num)).1
    exact (l.hasFDerivAt.comp_hasDerivAt t ((segment_deriv x p t).add_const n)).sub
      (r.hasFDerivAt.comp_hasDerivAt t ((segment_deriv x p t).sub_const n))
  obtain ⟨t,ht,e⟩ := mvt (by norm_num : (-1:ℝ) < 1) der
  obtain ⟨s,hs,l⟩ := mixed_mvt (x := x+t • p) (u := n) (v := p) (G := G)
    fun k hk => (regular t (Ioo_subset_Icc_self ht) k hk).2
  simp only [f,g,one_smul,neg_smul,← sub_eq_add_neg] at e
  unfold pairSum
  rw [show x+(p-n) = x+p-n by abel,show x-(p-n) = x-p+n by abel,
    show x+(p+n) = x+p+n by abel,show x-(p+n) = x-p-n by abel]
  linarith [lower t ht s hs]

variable {ι : Type} [Fintype ι]

/-- `H i k` denotes the block of the Hessian evaluated on the two
displacement vectors. Only the weighted square form must be nonnegative. -/
lemma symmetrize (H : ι → ι → ℝ) (d a : ι → ℝ)
    (sym : ∀ i k, H i k = H k i) (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 ≤ a i)
    (pos : 0 ≤ ∑ i, ∑ k, (Real.sqrt (d i)*Real.sqrt (a i)) *
      (Real.sqrt (d k)*Real.sqrt (a k)) * H i k) :
    -(∑ i, ∑ k, (Real.sqrt (d i)*Real.sqrt (a k) -
        Real.sqrt (d k)*Real.sqrt (a i))^2/2 * |H i k|) ≤
      ∑ i, ∑ k, d i*a k*H i k := by
  have sw : (∑ i, ∑ k, d k*a i*H i k) = ∑ i, ∑ k, d i*a k*H i k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [sym]
  have bound (i k) :
      (Real.sqrt (d i)*Real.sqrt (a i)) * (Real.sqrt (d k)*Real.sqrt (a k)) * H i k ≤
        (Real.sqrt (d i)*Real.sqrt (a k)-Real.sqrt (d k)*Real.sqrt (a i))^2/2 * |H i k| +
        (d i*a k*H i k + d k*a i*H i k)/2 := by
    have b := mul_le_mul_of_nonneg_left (neg_le_abs (H i k)) (show 0 ≤
      (Real.sqrt (d i)*Real.sqrt (a k)-Real.sqrt (d k)*Real.sqrt (a i))^2/2 by positivity)
    refine le_trans (le_of_eq ?_) (add_le_add b le_rfl)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt (hd i),Real.sq_sqrt (ha k),
      Real.sq_sqrt (hd k),Real.sq_sqrt (ha i)]
    ring
  have e := pos.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => bound i k)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,sw] at e
  linarith

end Orient.Swap
