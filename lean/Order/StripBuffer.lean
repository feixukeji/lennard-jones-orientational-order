import Order.MiddleIndex
import Order.StripRadius
import Orient.Swap.Str.Smooth

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

lemma period_label {M : ℕ} (h : 0 < M) {i : Vib.Sites M} {v : Lattice}
    (m : siteLabel i + v ∈ Concrete.square M) :
    siteLabel (Vib.FinVol.translation h v i) = siteLabel i+v := by
  rw [← labels_square] at m
  obtain ⟨j,_,eq⟩ := mem_image.mp m
  have read (u : Field M) : u (Vib.FinVol.translation h v i) = u j := by
    rw [← Vib.FinVol.reindex h u i v,← fullRead_add h,← eq]
    exact congrFun (read_period h u) j
  suffices Vib.FinVol.translation h v i = j by rw [this,eq]
  by_contra ne
  have e := read (fun k => if k = j then !₂[1,0] else 0)
  simp [ne] at e
  exact (one_ne_zero : (1:ℝ) ≠ 0) (by simpa using (congrArg (fun w : Plane => w 0) e).symm)

private lemma strip_buffer {R n : ℕ} {both : Bool} {x v : Lattice}
    (m : x ∈ strips R (n+1) both) (small : 2*rad v ≤ R) : x+v ∈ Ring R := by
  obtain ⟨_,lo,hi⟩ := mem_filter.mp (strips_in both m)
  have depth := depth_small R (n+1)
  have delta : rad (x+v) ≤ rad x + rad v ∧ rad x ≤ rad (x+v) + rad v := by
    simp only [rad,Prod.fst_add,Prod.snd_add]
    omega
  exact annulus_mem.mpr ⟨by omega,by omega⟩

theorem short_active {R n : ℕ} {A : ℝ} {both : Bool} (h : 0 < R) (large : 4*A ≤ R)
    (hw : 0 < width R (n+1)) (u : Ring R → Plane)
    (fixed : ∀ i : Ring R, |sigma (coord R (n+1) both i)| = 1 → u i = 0)
    (i : Vib.Sites (100*R)) (v : Lattice) (near : ‖Vib.pt v‖ ≤ A)
    (active : Vib.relative i (Run.periodField (100*R) (extendByZero (Ring R) u)) v ≠ 0) :
    siteLabel i ∈ Ring R ∧ siteLabel i + v ∈ Ring R := by
  have hm : 0 < 100*R := by positivity
  let j := Vib.FinVol.translation hm v i
  let W := extendByZero (Ring R) u
  have off {x : Lattice} (out : x ∉ strips R (n+1) both) : W x = 0 := by
    by_cases m : x ∈ Ring R
    · have endpoint : coord R (n+1) both x = 0 ∨ coord R (n+1) both x = 1 := by
        obtain ⟨lo,hi⟩ := coord_unit (both := both) hw x
        rcases lo.eq_or_lt with e|a
        · exact .inl e.symm
        exact .inr (hi.eq_or_lt.resolve_right fun b => out (coord_inside hw ⟨a,b⟩))
      refine (show W x = u ⟨x,m⟩ from dite_eq_left m).trans (fixed _ ?_)
      change |sigma (coord R (n+1) both x)| = 1
      rcases endpoint with e|e <;> rw [e] <;> norm_num [sigma,theta,denom]
    exact dite_eq_right m
  have hit : siteLabel i ∈ strips R (n+1) both ∨ siteLabel j ∈ strips R (n+1) both := by
    by_contra! miss
    apply active
    rw [Vib.relative,Vib.FinVol.reindex hm]
    change W (siteLabel j) - W (siteLabel i) = 0
    rw [off miss.1,off miss.2,sub_zero]
  have small : 2*rad v ≤ R := by
    have bound := (hex_lower one_pos v).trans near
    have r : (rad v:ℝ) ≤ hex v := Nat.cast_le.mpr (le_max_left _ _)
    exact_mod_cast (show 2*(rad v:ℝ) ≤ R by
      linarith only [bound,large,r,Nat.cast_nonneg (α := ℝ) (hex v)])
  rcases hit with m|m
  · exact ⟨(mem_filter.mp (strips_in both m)).1,strip_buffer m small⟩
  have prev : siteLabel j + -v ∈ Ring R := strip_buffer m (by simpa [rad] using small)
  have back : Vib.FinVol.translation hm (-v) j = i := by
    change (Vib.torus hm 0).tr (-v) ((Vib.torus hm 0).tr v i) = i
    rw [← Vib.Crystal.shift,add_neg_cancel,Vib.Crystal.zero]
  have eq := period_label hm (i := j) (v := -v) (mem_filter.mp prev).1
  rw [back] at eq
  rw [eq,add_assoc,neg_add_cancel,add_zero]
  exact ⟨prev,(mem_filter.mp (strips_in both m)).1⟩

end Orient.Swap.Str
