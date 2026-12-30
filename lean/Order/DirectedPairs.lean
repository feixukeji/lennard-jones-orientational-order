import Order.PhononTail
import Orient.Vib.Mod.Periodic

/-! Lemma A.1 on a complete torus, with independent directed lists.
The period need not exceed the cutoff. The lower bound is in terms of
the nearest-neighbour form, so constant displacements are allowed. -/
noncomputable section
open LJ LJ.Exp Finset Filter Orient.Concrete
namespace Orient.Vib.Mod

variable {M : ℕ} {a : Params} {x R δ B : ℝ} {I : Sites M → Finset Lattice}

def directed (a : Params) (x : ℝ) (I : Sites M → Finset Lattice) (u : Field M) :=
  ∑ i, (∑ v ∈ I i, pair a (triPoint x v) (relative i u v))/2

lemma directed_smooth (m : Margin a x) (ne : ∀ i, 0 ∉ I i) :
    ContDiff ℝ 2 (directed a x I) := by
  unfold directed
  apply ContDiff.sum
  intro i _
  apply ContDiff.div_const
  apply ContDiff.sum
  intro v hv
  have nz : v ≠ 0 := fun e => ne i (e ▸ hv)
  exact ((pair_smooth m (tri_le nz _)).comp (relative_smooth i v)).of_le (by norm_num)

lemma directed_hessian (m : Margin a x) (ne : ∀ i, 0 ∉ I i) (u b : Field M) :
    D₂ (directed a x I) u b b = ∑ i, (∑ v ∈ I i,
      D₂ (pair a (triPoint x v)) (relative i u v) (relative i b v) (relative i b v))/2 := by
  let G := fun i v => fderiv ℝ (pair a (triPoint x v)) (relative i u v) (relative i b v)
  let H := fun i v => D₂ (pair a (triPoint x v)) (relative i u v) (relative i b v) (relative i b v)
  have e (i) (v) (hv : v ∈ I i) : Line (fun t : ℝ =>
      pair a (triPoint x v) (relative i (u+t • b) v)) (G i v) (H i v) := by
    have nz : v ≠ 0 := fun e => ne i (e ▸ hv)
    simp only [relative_line]
    exact Line.along ((pair_smooth m (tri_le nz x)).of_le (m := 2) (by norm_num)).contDiffAt _
  have f (i) : Line (fun t : ℝ =>
      (∑ v ∈ I i, pair a (triPoint x v) (relative i (u+t • b) v))/2)
      ((∑ v ∈ I i, G i v)/2) ((∑ v ∈ I i, H i v)/2) := by
    simpa only [div_eq_inv_mul] using (Line.sum (e i)).scale (2:ℝ)⁻¹
  exact (Line.along (x := u) (directed_smooth m ne).contDiffAt b).second.deriv.symm.trans
    (Line.sum (s := univ) (fun i _ => f i)).second.deriv

lemma pair_decay (w : Window) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ x ∈ FinVol.interval a.w, ∀ v : Lattice, v ≠ 0 →
      ∀ q b : Plane, |D₂ (pair a (triPoint x v)) q b b| ≤ B / ‖pt v‖^8 * ‖b‖^2 := by
  let l := ell w.m w.n (right w+1)
  have p : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have hl : 0 < l := ell_pos (hn w) w.hm (by linarith)
  obtain ⟨C,hC,k⟩ := ideal_bound w hl
  refine ⟨1+C/l^8,by positivity,?_⟩
  have hw : ∀ᶠ a in table w, a.w = w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [hw,small_pair w one_pos] with a ha h
  intro x hx v hv q b
  have he : l ≤ x := by rw [ha] at hx; exact hx.1.le
  have px := hl.trans_le he
  have t := k _ (he.trans (tri_le hv x)) b
  conv_rhs at t => rw [pt_scale,norm_smul,Real.norm_of_nonneg px.le,mul_pow,← div_div]
  have d := h _ hx v hv q b
  rw [ha] at d
  have tri := abs_sub_le (D₂ (pair a (triPoint x v)) q b b) (ideal w (triPoint x v) b) 0
  rw [sub_zero,sub_zero] at tri
  refine tri.trans ((add_le_add d t).trans ?_)
  rw [add_div,add_mul,one_mul,one_div,inv_mul_eq_div]
  exact add_le_add le_rfl (by gcongr)

private lemma drop_cost (hm : 0 < M) (m : Margin a x)
    (ne : ∀ i, 0 ∉ I i) (sub : ∀ i, offsets R ⊆ I i)
    (hd : 0 < δ) (law : ∀ v : Lattice, R < ‖pt v‖ → ∀ q b : Plane,
      |D₂ (pair a (triPoint x v)) q b b| ≤ δ * majorant v * ‖b‖^2)
    (u b : Field M) :
    |D₂ (directed a x I) u b b - D₂ (pairs a x R) u b b| ≤ δ * edges b := by
  let T := univ.biUnion I
  let s := 1 + ∑ v ∈ T, ‖pt v‖
  have hs : 1 ≤ s := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  have inc (i) : I i ⊆ offsets s := by
    intro v hv
    have inT : v ∈ T := mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
    exact (offsets_iff _ _).mpr ⟨fun e => ne i (e ▸ hv),
      (single_le_sum (f := fun z => ‖pt z‖) (fun _ _ => norm_nonneg _) inT).trans
        (le_add_of_nonneg_left zero_le_one)⟩
  rw [directed_hessian m ne,pairs_hessian m,← sum_div,← sum_div,← sub_div,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (periodic_majorant hs hm b) hd.le)
  rw [← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (by norm_num)
  intro i _
  rw [← sum_sdiff_eq_sub (sub i),mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (inc i)) ?_))
  · intro v hv
    obtain ⟨h,h'⟩ := mem_sdiff.mp hv
    have nz : v ≠ 0 := fun e => ne i (e ▸ h)
    have gt : R < ‖pt v‖ := lt_of_not_ge fun l => h' ((offsets_iff _ _).mpr ⟨nz,l⟩)
    rw [← mul_assoc]
    exact law _ gt _ _
  exact fun v _ _ => mul_nonneg hd.le (mul_nonneg (majorant_nn v) (sq_nonneg _))

/-- The short list is chosen before the temperature and the displacement.
All longer pairs may be kept or omitted separately at each root. -/
theorem directed_pairs (w : Window) :
    ∃ R c C : ℝ, 1 ≤ R ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ a in table w, ∀ x ∈ FinVol.interval a.w,
      ∀ M : ℕ, 0 < M → ∀ I : Sites M → Finset Lattice, (∀ i, 0 ∉ I i) →
        (∀ i, offsets R ⊆ I i) → ∀ u b : Field M,
          c*edges b ≤ D₂ (directed a x I) u b b ∧
            D₂ (directed a x I) u b b ≤ C*edges b := by
  obtain ⟨c,C,hc,hC,h⟩ := periodic_pairs w
  obtain ⟨B,hB,bound⟩ := pair_decay w
  obtain ⟨R,hr,r⟩ := tail_cutoff hB (by positivity : 0 < c/2)
  refine ⟨R,c/2,C+c/2,hr,by positivity,by positivity,?_⟩
  filter_upwards [h,bound,FinVol.domains w] with a ha ba dom
  intro x hx M hm I ne sub u b
  have t (v) (hv : R < ‖pt v‖) (q z : Plane) :
      |D₂ (pair a (triPoint x v)) q z z| ≤ c/2 * majorant v * ‖z‖^2 := by
    have nz : v ≠ 0 := by
      intro e
      have g := hr.trans_lt hv
      have z : pt 0 = 0 := by ext i; fin_cases i <;> simp [pt,triPoint]
      rw [e,z,norm_zero] at g
      exact not_lt_of_ge zero_le_one g
    exact (ba _ hx _ nz q z).trans (mul_le_mul_of_nonneg_right (r _ hv) (sq_nonneg _))
  obtain ⟨lo,hi⟩ := abs_le.mp (drop_cost hm (dom.margin x hx) ne sub (by positivity) t u b)
  obtain ⟨l,k⟩ := ha x hx M hm R hr u b
  constructor <;> linarith

end Orient.Vib.Mod
