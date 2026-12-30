import Order.LineRemainder

noncomputable section
open LJ Real Filter Topology
open scoped Classical
namespace Orient.Vib.Mod

lemma ratio_mixed {B D H : ℝ} (hb : 0 ≤ B) (hd : 0 < D) (hh : 0 < H)
    {F : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (sm : ContDiffAt ℝ 2 F x)
    (diag : ∀ v : ℝ × ℝ, |D₂ F x v v| ≤ B*(|v.1| *D+|v.2| *H)^2) :
    |D₂ F x (1,0) (0,1)| ≤ 2*B*D*H := by
  let u : ℝ × ℝ := (1,0)
  let v : ℝ × ℝ := (0,1)
  have sym : D₂ F x v u = D₂ F x u v := sm.isSymmSndFDerivAt (by simp) v u
  have pol : D₂ F x (H,D) (H,D) - D₂ F x (H,-D) (H,-D) =
      4*H*D * D₂ F x u v := by
    rw [show (H,D) = H • u + D • v by simp [u, v],
      show (H,-D) = H • u - D • v by simp [u, v]]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, sym]
    ring
  have bound (r : ℝ) (hr : |r| ≤ D) :
      |D₂ F x (H,r) (H,r)| ≤ B*(H*D+D*H)^2 := by
    refine (diag (H,r)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hb)
    rw [abs_of_pos hh]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hh.le)
  have est := (abs_sub _ _).trans (add_le_add (bound D (abs_of_pos hd).le)
    (bound (-D) (by rw [abs_neg, abs_of_pos hd])))
  have pos : 0 < 4*H*D := by positivity
  rw [pol, abs_mul, abs_of_pos pos] at est
  exact le_of_mul_le_mul_left (est.trans_eq (by ring)) pos

lemma response_change {B D H : ℝ} (hb : 0 ≤ B) (hd : 0 < D) (hh : 0 < H)
    {F : ℝ × ℝ → ℝ} (sm : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 F (t,0))
    (diag : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ v : ℝ × ℝ,
      |D₂ F (t,0) v v| ≤ B*(|v.1| *D+|v.2| *H)^2) :
    |deriv (fun u => F (1,u)) 0 - deriv (fun u => F (0,u)) 0| ≤ 2*B*D*H := by
  let g (t : ℝ) := fderiv ℝ F (t,0) (0,1)
  let G (t : ℝ) := D₂ F (t,0) (1,0) (0,1)
  have vertical (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      deriv (fun u => F (t,u)) 0 = g t := by
    have path : HasDerivAt (fun u : ℝ => (t,u)) (0,1) 0 :=
      (hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)
    exact ((sm t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 path |>.deriv
  have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt g (G t) t := by
    have path : HasDerivAt (fun u : ℝ => (u,(0:ℝ))) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)
    have d := ((sm t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have along := d.hasFDerivAt.comp_hasDerivAt t path
    simpa only [map_zero, add_zero] using! along.clm_apply (hasDerivAt_const t ((0,1) : ℝ × ℝ))
  obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope g G zero_lt_one
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => der x (Set.Ioo_subset_Icc_self hx))
  rw [sub_zero, div_one] at slope
  rw [vertical 1 ⟨zero_le_one, le_rfl⟩, vertical 0 ⟨le_rfl, zero_le_one⟩, ← slope]
  have mem := Set.Ioo_subset_Icc_self ht
  exact ratio_mixed hb hd hh (sm t mem) (diag t mem)

end Orient.Vib.Mod
