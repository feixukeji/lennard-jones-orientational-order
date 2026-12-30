import Order.PinnedForm

noncomputable section
open LJ LJ.Exp Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

theorem continuation_bound (w : Window) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ a in table w, ∀ {ι : Type} [Fintype ι] {N : ℕ} {l s : ℝ}
      {Z X : ι → Patch}, l ∈ FinVol.interval a.w → Consistent N Z X →
      1 ≤ s → radius s ≤ N → Aligned N l ρ Z → ∀ U : ι → Patch,
      |deriv (deriv (pairLine a Z X U s)) 0 - elastic Z X w.m w.n s| ≤
        2*ε*nearest X := by
  let d := ell w.m w.n (right w+1)/2
  have right_gt : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have hd : 0 < d := half_pos (ell_pos (hn w) w.hm (by linarith))
  obtain ⟨r,hr,perturb⟩ := Mod.pair_perturbation w hd (by positivity : 0 < ε*d^8)
  have params : ∀ᶠ a in table w, a.w = w ∧ a.η < d/2 ∧ a.pairTol ≤ r := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with η small
    intro L _ Ct _ ct _
    filter_upwards [knobs_large (by decide : 3 < 26) r⁻¹] with f hf
    refine .of_forall fun _ _ _ => ⟨rfl,small,?_⟩
    exact (inv_anti₀ (inv_pos.mpr hr) hf.le).trans_eq (inv_inv r)
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [params,FinVol.domains w] with a ha dom
  intro ι _ N l s Z X mem h hs size near U
  have m := dom.margin l mem
  have margin : Margin a d := ⟨m.eta,by linarith only [ha.2.1],m.beta,m.tol,m.small⟩
  have low : 2*d ≤ l := by
    rw [ha.1] at mem
    unfold d
    linarith only [mem.1]
  have lp : 0 < l := by linarith only [hd,low]
  have length (v) (hv : v ∈ offsets s) (i : ι) :
      d ≤ ‖edge Z v i‖ ∧ d*‖pt v‖ ≤ ‖edge Z v i‖ := by
    obtain ⟨nz,bound⟩ := (offsets_iff v s).mp hv
    have err : ‖edge Z v i - triPoint l v‖ ≤ d := by
      have z := near i 0 (Nat.zero_le N)
      rw [triPoint_zero,sub_zero] at z
      rw [edge,sub_right_comm]
      exact (norm_sub_le _ _).trans (by linarith only [near i v (covered_hex size bound),z])
    rw [norm_sub_rev] at err
    have diff := (norm_sub_norm_le _ _).trans err
    rw [pt_scale,norm_smul,Real.norm_of_nonneg lp.le] at diff
    have unit : d ≤ d*‖pt v‖ := le_mul_of_one_le_right hd.le (Mod.tri_le nz 1)
    suffices lb : d*‖pt v‖ ≤ ‖edge Z v i‖ from ⟨unit.trans lb,lb⟩
    linarith only [unit,diff,mul_le_mul_of_nonneg_right low (norm_nonneg (pt v))]
  let F v i (t : ℝ) := pair a (edge Z v i) (edge U v i + t • edge X v i)
  have line (v) (hv : v ∈ offsets s) (i : ι) :
      Mod.Line (F v i) (deriv (F v i) 0) (deriv (deriv (F v i)) 0) := by
    have sm := (pair_smooth margin (length v hv i).1).of_le (m := 2) (by norm_num)
    have q := Mod.Line.along (sm.contDiffAt (x := edge U v i)) (edge X v i)
    exact ⟨q.near,q.first.differentiableAt.hasDerivAt,q.second.differentiableAt.hasDerivAt⟩
  have second : deriv (deriv (pairLine a Z X U s)) 0 =
      (∑ v ∈ offsets s, ∑ i, deriv (deriv (F v i)) 0)/2 := by
    have total := Mod.Line.sum (s := offsets s) fun v hv =>
      Mod.Line.sum (s := univ) fun i _ => line v hv i
    change deriv (deriv (fun t => (∑ v ∈ offsets s, ∑ i, F v i t)/2)) 0 = _
    simpa only [div_eq_inv_mul] using (total.scale (2:ℝ)⁻¹).second.deriv
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.kernel hs size) he.le).trans_eq (by ring))
  rw [second,elastic,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← sum_sub_distrib,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  rw [form,← sum_sub_distrib,grad,sum_div,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  obtain ⟨base,scale⟩ := length v hv i
  refine (perturb a ha.1 margin.beta ⟨margin.tol,ha.2.2⟩ _ base (edge U v i) (edge X v i)).trans ?_
  have pos : 0 < ‖pt v‖ := zero_lt_one.trans_le (Mod.tri_le ((offsets_iff v s).mp hv).1 1)
  calc
    _ ≤ ε*d^8/(d*‖pt v‖)^8*‖edge X v i‖^2 := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) scale 8)) (sq_nonneg _)
    _ = _ := by rw [mul_pow,← div_div,mul_div_cancel_right₀ _ (by positivity)]; ring

end Orient.Vib.Pinned
