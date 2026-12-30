import Orient.Thin.Tensor

open LJ Finset
open scoped Classical
namespace Orient.Thin.Cluster

-- Apply the mean value inequality to the r-th derivative, including r = 0.
private lemma column_quotient_bound {f : Plane → ℝ} {r : ℕ}
    (hf : ContDiff ℝ (r+1 : ℕ) f) {z w : Plane} {t M : ℝ}
    (hw : ‖w‖ = |t|) (hM : 0 ≤ M)
    (h : ∀ y : Plane, ‖y - z‖ ≤ ‖w‖ → ‖iteratedFDeriv ℝ (r+1) f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ r (fun u => (f (u+w) - f u) / t) z‖ ≤ M := by
  have hf' : ContDiffAt ℝ r f z := hf.contDiffAt.of_le (by simp)
  have hg : ContDiffAt ℝ r (fun u => f (u+w)) z :=
    (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.of_le (by simp)
  have hd : ContDiffAt ℝ r ((fun u => f (u+w)) - f) z := hg.sub hf'
  have e : (fun u => (f (u+w) - f u) / t) = t⁻¹ • ((fun u => f (u+w)) - f) := by
    funext u
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul]
  rw [e,iteratedFDeriv_const_smul_apply hd,iteratedFDeriv_sub_apply hg hf',
    iteratedFDeriv_comp_add_right,norm_smul,norm_inv,Real.norm_eq_abs,← div_eq_inv_mul]
  by_cases ht : t = 0
  · simp [ht,hM]
  rw [div_le_iff₀ (abs_pos.mpr ht),← hw]
  have hb := (convex_closedBall z ‖w‖ : Convex ℝ _).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := iteratedFDeriv ℝ r f) (x := z) (y := z+w) (C := M)
    (fun y _ => hf.differentiable_iteratedFDeriv (m := r) (by exact_mod_cast Nat.lt_succ_self r) y)
    (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv]
      exact h y (mem_closedBall_iff_norm.mp hy))
    (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.mpr (by simp))
  simpa only [add_sub_cancel_left] using hb

-- Centering makes a deletion act as the identity, even for repeated deletions.
private lemma centered_column_bound {k : ℕ} (i : Fin k) {x : Args k}
    (A : Finset (Fin k)) {M : ℝ} (hM : 0 ≤ M)
    (L : Grid k) (h : ∀ q ∈ L, q.1.1 = i) {f : Plane → ℝ}
    (hf : ContDiff ℝ L.length f) (c : ℝ) (v : |f (x i) - c| ≤ M)
    (j : ∀ z : Plane, ‖z - x i‖ ≤ radius L → ∀ r : ℕ, 1 ≤ r → r ≤ L.length →
      ‖iteratedFDeriv ℝ r f z‖ ≤ M) :
    |delta L (fun z B => if i ∈ B then f (z i) - c else 0) x A| ≤ M := by
  induction L generalizing f c with
  | nil =>
    rw [delta]
    split
    · exact v
    · simpa using hM
  | cons q L ih =>
    have hq := h q (List.mem_cons_self ..)
    have hl : ∀ p ∈ L, p.1.1 = i := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [List.length_cons] at hf
    have hf' : ContDiff ℝ L.length f := hf.of_le (by simp)
    simp only [radius_cons,List.length_cons] at j
    rw [delta]
    rcases q with ⟨⟨a,d⟩,t⟩
    change a = i at hq
    subst a
    cases d with
    | none =>
      have he : endpoints ((i,none),t) (fun z B => if i ∈ B then f (z i) - c else 0) =
          fun z B => if i ∈ B then f (z i) - c else 0 := by
        funext z B
        simp [endpoints,shift,omitAt,divisor]
      rw [he]
      refine ih hl hf' c v fun z hz r hr hr' => ?_
      exact j z (hz.trans (le_add_of_nonneg_left (norm_nonneg _))) r hr (Nat.le_succ_of_le hr')
    | some d =>
      let w := shift ((i,some d),t) i
      have hw : ‖w‖ = |t| := by simp [w,shift,dir,norm_smul,Real.norm_eq_abs]
      let g := fun u : Plane => (f (u+w) - f u) / t
      have he : endpoints ((i,some d),t) (fun z B => if i ∈ B then f (z i) - c else 0) =
          fun z B => if i ∈ B then g (z i) - 0 else 0 := by
        funext z B
        by_cases ha : i ∈ B <;> simp [endpoints,omitAt,divisor,ha,g,w]
      have hg : ContDiff ℝ L.length g := by
        have hh : ContDiff ℝ L.length (fun u => f (u+w)) :=
          hf'.comp (contDiff_id.add contDiff_const)
        exact (hh.sub hf').div_const t
      have hj (z : Plane) (hz : ‖z - x i‖ ≤ radius L) (r : ℕ) (hr : r ≤ L.length) :
          ‖iteratedFDeriv ℝ r g z‖ ≤ M := by
        refine column_quotient_bound (hf.of_le ?_) hw hM ?_
        · exact_mod_cast Nat.succ_le_succ hr
        intro y hy
        refine j y ?_ (r+1) (Nat.succ_pos _) (Nat.succ_le_succ hr)
        rw [← sub_add_sub_cancel y z (x i)]
        exact (norm_add_le _ _).trans
          (add_le_add (hy.trans (norm_le_pi_norm (shift ((i,some d),t)) i)) hz)
      rw [he]
      refine ih hl hg 0 ?_ (fun z hz r _ hr => hj z hz r hr)
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,sub_zero] using
        hj (x i) (by simpa using radius_nonneg L) 0 (Nat.zero_le _)

theorem column_bound {k : ℕ} (i : Fin k) {f : Plane → ℝ} {x : Args k}
    (L : Grid k) (A : Finset (Fin k)) (h : ∀ q ∈ L, q.1.1 = i)
    (hn : L ≠ []) (hs : L.length ≤ 7) (hf : ContDiff ℝ 7 f)
    {M : ℝ} (hM : 0 ≤ M) (c : ℝ)
    (v : |f (x i) - c| ≤ M)
    (j : ∀ z : Plane, ‖z - x i‖ ≤ radius L → ∀ r : ℕ, 1 ≤ r → r ≤ 7 →
      ‖iteratedFDeriv ℝ r f z‖ ≤ M) :
    |delta L (fun z B => if i ∈ B then f (z i) else c) x A| ≤ M := by
  have hb := centered_column_bound (x := x) i A hM L h (f := f)
    (hf.of_le (by exact_mod_cast hs)) c v (fun z hz r hr hr' => j z hz r hr (hr'.trans hs))
  cases L with
  | nil => exact (hn rfl).elim
  | cons q L =>
    have he : endpoints q (fun z B => if i ∈ B then f (z i) else c) =
        endpoints q (fun z B => if i ∈ B then f (z i) - c else 0) := by
      funext z B
      simp only [endpoints]
      split_ifs <;> ring
    rw [delta,he]
    exact hb

end Orient.Thin.Cluster
