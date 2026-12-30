import Orient.Vib.Mod.Pair
import Orient.Vib.Mod.Kernel
import Orient.Vib.Fin.Interval

/-! Perturbed periodic phonon estimate, uniform over the spacing interval,
the field and every full Euclidean cutoff (including the short list). -/
noncomputable section
open LJ LJ.Exp Finset Filter Orient.Concrete
namespace Orient.Vib.Mod

variable {M : ℕ} {a : Params} {x s δ : ℝ}

def pairs (a : Params) (x s : ℝ) (u : Field M) :=
  ∑ i, (∑ v ∈ offsets s, pair a (triPoint x v) (relative i u v))/2

lemma tri_le {v : Lattice} (h : v ≠ 0) (x : ℝ) : x ≤ ‖triPoint x v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_triPoint_sq]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨_,h⟩)

lemma relative_line (u b : Field M) (i : Sites M) (v : Lattice) (t : ℝ) :
    relative i (u+t • b) v = relative i u v+t • relative i b v := by
  have hm := (Nat.zero_le _).trans_lt i.1.isLt
  simp only [relative,periodic,hm,↓reduceDIte,Pi.add_apply,Pi.smul_apply,smul_sub]
  abel

lemma pairs_smooth (m : Margin a x) (s : ℝ) : ContDiff ℝ 2 (pairs a x s (M := M)) := by
  unfold pairs
  apply ContDiff.sum
  intro i _
  apply ContDiff.div_const
  apply ContDiff.sum
  intro v hv
  exact ((pair_smooth m (tri_le ((offsets_iff _ _).mp hv).1 _)).comp
    (relative_smooth i v)).of_le (by norm_num)

lemma pairs_hessian (m : Margin a x) (s : ℝ) (u b : Field M) :
    D₂ (pairs a x s) u b b =
      ∑ i, (∑ v ∈ offsets s, D₂ (pair a (triPoint x v))
        (relative i u v) (relative i b v) (relative i b v))/2 := by
  let G := fun i v => fderiv ℝ (pair a (triPoint x v)) (relative i u v) (relative i b v)
  let H := fun i v => D₂ (pair a (triPoint x v))
    (relative i u v) (relative i b v) (relative i b v)
  have e (i) (v) (hv : v ∈ offsets s) : Line (fun t : ℝ =>
      pair a (triPoint x v) (relative i (u+t • b) v)) (G i v) (H i v) := by
    simp only [relative_line]
    exact Line.along ((pair_smooth m (tri_le ((offsets_iff _ _).mp hv).1 _)).of_le
      (m := 2) (by norm_num)).contDiffAt _
  have f (i) : Line (fun t : ℝ =>
      (∑ v ∈ offsets s, pair a (triPoint x v) (relative i (u+t • b) v))/2)
      ((∑ v ∈ offsets s, G i v)/2) ((∑ v ∈ offsets s, H i v)/2) := by
    simpa only [div_eq_inv_mul] using (Line.sum (e i)).scale (2:ℝ)⁻¹
  exact (Line.along (x := u) (pairs_smooth m s).contDiffAt b).second.deriv.symm.trans
    (Line.sum (s := univ) (fun i _ => f i)).second.deriv

def SmallPair (a : Params) (x δ : ℝ) :=
  ∀ v : Lattice, v ≠ 0 → ∀ q b : Plane,
    |D₂ (pair a (triPoint x v)) q b b - ideal a.w (triPoint x v) b| ≤
      δ*(‖b‖^2/‖pt v‖^8)

lemma perturb_sum (m : Margin a x) (hd : 0 ≤ δ) (h : SmallPair a x δ)
    (hs : 1 ≤ s) (hm : 0 < M) (u b : Field M) :
    |D₂ (pairs a x s) u b b - torusForm a.w.m a.w.n x s b| ≤ 2*δ*edges b := by
  rw [pairs_hessian m,torusForm,← sum_div,← sum_div,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine le_trans (b := (∑ i, ∑ v ∈ offsets s,
    δ*(‖periodic b i v-b i‖^2/‖pt v‖^8))/2) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv =>
      h v ((offsets_iff _ _).mp hv).1 _ _)
  simp only [← mul_sum,mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left (periodic_kernel hs hm b) hd]

lemma small_pair (w : Window) (hd : 0 < δ) :
    ∀ᶠ a in table w, ∀ x ∈ FinVol.interval a.w, SmallPair a x δ := by
  let l := ell w.m w.n (right w+1)
  have q : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have hl : 0 < l := ell_pos (hn w) w.hm (by linarith)
  obtain ⟨r,hr,g⟩ := pair_perturbation w hl (show 0 < δ*l^8 by positivity)
  have p : ∀ᶠ a in table w, a.w = w ∧ a.pairTol ≤ r := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 3 < 26) r⁻¹] with f hf
    refine .of_forall fun _ _ _ => ⟨rfl,?_⟩
    exact (inv_anti₀ (inv_pos.mpr hr) hf.le).trans_eq (inv_inv r)
  filter_upwards [p,FinVol.domains w] with a ha dom
  intro x hx v hv y b
  have m := dom.margin x hx
  have h : l ≤ x := by rw [ha.1] at hx; exact hx.1.le
  have he := tri_le hv x
  have e := g a ha.1 m.beta ⟨m.tol,ha.2⟩ _ (h.trans he) y b
  rw [(Line.along ((pair_smooth m he).of_le (m := 2) (by norm_num)).contDiffAt
    (x := y) b).second.deriv,← ha.1] at e
  refine e.trans ?_
  rw [pt_scale,norm_smul,Real.norm_of_nonneg (hl.le.trans h),mul_pow]
  have z := hl.trans_le h
  calc
    _ ≤ δ*x^8/(x^8*‖pt v‖^8)*‖b‖^2 := by gcongr
    _ = _ := by rw [← div_div,mul_div_cancel_right₀ _ (by positivity)]; ring

theorem periodic_pairs (w : Window) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ a in table w, ∀ x ∈ FinVol.interval a.w,
      ∀ M : ℕ, 0 < M → ∀ s : ℝ, 1 ≤ s → ∀ u b : Field M,
        c*edges b ≤ D₂ (pairs a x s) u b b ∧ D₂ (pairs a x s) u b b ≤ C*edges b := by
  have q : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  obtain ⟨c,C,hc,hC,H⟩ := phonon_uniform w.hn w.hm (show 1 ≤ right w+1 by linarith)
  refine ⟨c/2,C+c,by positivity,by positivity,?_⟩
  have hw : ∀ᶠ a in table w, a.w = w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [hw,small_pair w (by positivity : 0 < c/4),FinVol.domains w] with a ha g d
  intro x hx M hm s hs u b
  have p := abs_le.mp (perturb_sum (d.margin x hx) (by positivity) (g x hx) hs hm u b)
  have hx' := hx
  rw [ha] at hx'
  obtain ⟨t,ht,he⟩ := FinVol.interval_param (subset_closure hx')
  have lo : 0 < x := he ▸ ell_pos (hn w) w.hm (zero_lt_one.trans_le ht.1)
  rw [ha,torusForm_eq _ _ _ _ lo hm] at p
  obtain ⟨j,k⟩ := H t ht s hs (torus hm b)
  rw [he] at j k
  rw [edges_eq hm] at p ⊢
  constructor <;> linarith [mul_nonneg hc.le ((torus hm b).orbit_nn e)]

end Orient.Vib.Mod
