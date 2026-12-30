import Order.DirectedPairs
import Order.PairBilinear
import Orient.Swap.Str.Smooth

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def ringPairs (a : Params) (l : ℝ) (S : Finset Lattice) (X : S → Plane) :=
  (∑ i : S, ∑ j ∈ univ.erase i, pair a (triPoint l (j.val-i.val)) (X j-X i))/2

private lemma ring_pair_smooth {a : Params} {l : ℝ} (m : Vib.Margin a l)
    {S : Finset Lattice} {i j : S} (ne : j ≠ i) :
    ContDiff ℝ 2 (pair a (triPoint l (j.val-i.val))) := by
  have nz : j.val-i.val ≠ 0 := sub_ne_zero.mpr (fun e => ne (Subtype.ext e))
  exact (Vib.pair_smooth m (Vib.Mod.tri_le nz l)).of_le (by norm_num)

theorem ring_smooth {a : Params} {l : ℝ} (m : Vib.Margin a l) (S : Finset Lattice) :
    ContDiff ℝ 2 (ringPairs a l S) := by
  unfold ringPairs
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j hj
  have sub : ContDiff ℝ 2 (fun X : S → Plane => X j-X i) := by fun_prop
  exact (ring_pair_smooth m (mem_erase.mp hj).1).comp sub

theorem ring_hessian {a : Params} {l : ℝ} (m : Vib.Margin a l) {S : Finset Lattice}
    (X V : S → Plane) :
    Hess (ringPairs a l S) X V V = (∑ i : S, ∑ j ∈ univ.erase i,
      Vib.Mod.D₂ (pair a (triPoint l (j.val-i.val))) (X j-X i) (V j-V i) (V j-V i))/2 := by
  let P (i j : S) := pair a (triPoint l (j.val-i.val))
  let G (i j : S) := fderiv ℝ (P i j) (X j-X i) (V j-V i)
  let H (i j : S) := Vib.Mod.D₂ (P i j) (X j-X i) (V j-V i) (V j-V i)
  have term (i j : S) (hj : j ∈ univ.erase i) :
      Vib.Mod.Line (fun t : ℝ => P i j ((X+t • V) j-(X+t • V) i)) (G i j) (H i j) := by
    simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub]
    exact Vib.Mod.Line.along (ring_pair_smooth m (mem_erase.mp hj).1).contDiffAt _
  have total := (Vib.Mod.Line.sum (s := univ) fun i _ => Vib.Mod.Line.sum (term i)).scale (2:ℝ)⁻¹
  refine (Vib.Mod.Line.along (x := X) (ring_smooth m S).contDiffAt V).second.deriv.symm.trans ?_
  simpa only [ringPairs,H,P,div_eq_inv_mul] using total.second.deriv

private lemma ring_polar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (sm : ContDiff ℝ 2 F) (x u v : E) :
    Hess F x (u+v) (u+v) - Hess F x (u-v) (u-v) = 4*Hess F x u v := by
  have sym : fderiv ℝ (fderiv ℝ F) x v u = fderiv ℝ (fderiv ℝ F) x u v :=
    sm.contDiffAt.isSymmSndFDerivAt (by simp) v u
  simp only [Hess,map_add,map_sub,add_apply,sub_apply,sym]
  ring

private lemma ring_mixed {a : Params} {l : ℝ} (m : Vib.Margin a l) {S : Finset Lattice}
    (X V W : S → Plane) :
    Hess (ringPairs a l S) X V W = (∑ i : S, ∑ j ∈ univ.erase i,
      Vib.Mod.D₂ (pair a (triPoint l (j.val-i.val))) (X j-X i) (V j-V i) (W j-W i))/2 := by
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← ring_polar (ring_smooth m S),ring_hessian m,ring_hessian m,← sub_div,← mul_div_assoc]
  congr 1
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [add_sub_add_comm (V j) (W j) (V i) (W i),sub_sub_sub_comm (V j) (W j) (V i) (W i)]
  exact ring_polar (ring_pair_smooth m (mem_erase.mp hj).1) _ _ _

-- Only the two orientations of the edge joining i and j see both atoms.
private lemma pair_atoms {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → Plane →L[ℝ] Plane →L[ℝ] ℝ) (V : ι → Plane) {i j : ι} (ne : i ≠ j) :
    (∑ k, ∑ r ∈ univ.erase k, A k r (atom V i r-atom V i k) (atom V j r-atom V j k)) =
      A i j (-V i) (V j) + A j i (V i) (-V j) := by
  let f (k r : ι) := A k r (atom V i r-atom V i k) (atom V j r-atom V j k)
  have off (k r) (miss : ¬ ((k = i ∧ r = j) ∨ (k = j ∧ r = i))) : f k r = 0 := by
    have h : (k ≠ i ∧ r ≠ i) ∨ (k ≠ j ∧ r ≠ j) := by grind
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [f,atom,a,b]
  have left : ∑ r ∈ univ.erase i, f i r = f i j :=
    sum_eq_single_of_mem j (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
      fun r _ hr => off i r (by simp [ne,hr])
  have right : ∑ k ∈ univ.erase i, ∑ r ∈ univ.erase k, f k r = f j i := by
    rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
    · exact sum_eq_single_of_mem i (mem_erase.mpr ⟨ne,mem_univ _⟩)
        fun r _ hr => off j r (by simp [ne.symm,hr])
    intro k hk hkj
    exact sum_eq_zero fun r _ => off k r (by simp [(mem_erase.mp hk).1,hkj])
  change (∑ k, ∑ r ∈ univ.erase k, f k r) = _
  rw [← add_sum_erase _ _ (mem_univ i),left,right]
  simp [f,atom,ne,ne.symm]

theorem ring_block {a : Params} {l B : ℝ} (m : Vib.Margin a l)
    (hb : 0 < B)
    (decay : ∀ v : Lattice, v ≠ 0 → ∀ q b : Plane,
      |Vib.Mod.D₂ (pair a (triPoint l v)) q b b| ≤ B/‖Vib.pt v‖^8*‖b‖^2)
    {S : Finset Lattice} (X V : S → Plane) (i j : S) (ne : i ≠ j) :
    |block (ringPairs a l S) X V i j| ≤ 2*B/‖Vib.pt (j.val-i.val)‖^8*‖V i‖*‖V j‖ := by
  let A (k r : S) := Vib.Mod.D₂ (pair a (triPoint l (r.val-k.val))) (X r-X k)
  have cross (k r : S) (hr : r ≠ k) (u v : Plane) :
      |A k r u v| ≤ 2*B/‖Vib.pt (r.val-k.val)‖^8*‖u‖*‖v‖ := by
    have nz : r.val-k.val ≠ 0 := sub_ne_zero.mpr (fun e => hr (Subtype.ext e))
    rw [mul_div_assoc]
    refine Vib.Mod.joint_cross (ring_pair_smooth m hr).contDiffAt (by positivity)
      (norm_nonneg u) (norm_nonneg v) u v ?_
    intro s t
    refine (decay _ nz _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity))
    simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (s • u) (t • v)
  have left := cross i j ne.symm (-V i) (V j)
  have right := cross j i ne (V i) (-V j)
  have rev : ‖Vib.pt (i.val-j.val)‖ = ‖Vib.pt (j.val-i.val)‖ := by
    rw [← neg_sub j.val i.val,Vib.pt_neg,norm_neg]
  rw [norm_neg] at left
  rw [norm_neg,rev] at right
  rw [block,ring_mixed m,pair_atoms A V ne,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add left right))
    (by norm_num)).trans_eq (add_self_div_two _)

end Orient.Swap.Str
