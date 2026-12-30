import Orient.Evo.Lower
import Orient.Swap.Images

/-! The comparison on the complete periodic seam needs an error of
order β/M². A fourth-power tail follows from planar packing at each
root, also for a nonconstant periodic displacement. -/
noncomputable section
open LJ LJ.Local Real Set
open scoped Classical
namespace Orient.Evo.Low
open Concrete

def pairRemainder (a : Params) (M : ℕ) :=
  Swap.pairTail a.w a.η (a.η*(M:ℝ)/4)

theorem cut_tail {a : Params} {M : ℕ} (hη : 0 < a.η) (hm : 4 ≤ M)
    (Y : Lattice → Plane) (zero : Y 0 = 0)
    (sep : ∀ i j, a.η * ‖Rigid.T (i-j)‖ ≤ ‖Y i-Y j‖) :
    |(∑' v : Nonzero, V a (Y v.val)) - ∑ v ∈ offsets (M/4:ℝ), V a (Y v)| ≤
      pairRemainder a M := by
  let I := offsets (M/4:ℝ)
  let g := fun v : Nonzero => if v.val ∈ I then V a (Y v.val) else 0
  let f := fun v : Nonzero => if v.val ∈ I then 0 else V a (Y v.val)
  let J : Finset Nonzero := I.attach.image fun v => ⟨v.val,(mem_offsets.mp v.property).1⟩
  have m (v : Nonzero) : v ∈ J ↔ v.val ∈ I := by
    simp only [J,Finset.mem_image,Finset.mem_attach,true_and,Subtype.ext_iff]
    exact ⟨fun ⟨i,e⟩ => e ▸ i.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  have off (v : Nonzero) (h : v ∉ J) : g v = 0 := ite_eq_right (mt (m v).mpr h)
  have gs : Summable g := summable_of_ne_finset_zero off
  have eq : ∑' v, g v = ∑ v ∈ I, V a (Y v) := by
    rw [tsum_eq_sum off]
    unfold J
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach I (fun i => V a (Y i))]
      exact Finset.sum_congr rfl fun i _ => ite_eq_left i.property
    exact fun v _ w _ e => Subtype.ext (congrArg (fun x : Nonzero => x.val) e)
  have far (v : Nonzero) (h : f v ≠ 0) :
      a.η*(M:ℝ)/4 ≤ ‖Y v.val-0‖ ∧ f v = Gen.V a.w.m a.w.n ‖Y v.val-0‖ := by
    have out : v.val ∉ I := fun b => h (ite_eq_left b)
    have d : (M:ℝ)/4 ≤ ‖Rigid.T v.val‖ :=
      le_of_not_ge fun b => out (mem_offsets.mpr ⟨v.property,b⟩)
    have q := sep v.val 0
    rw [zero,sub_zero,sub_zero] at q
    rw [sub_zero,mul_div_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left d hη.le).trans q,ite_eq_right out⟩
  have spacing (i j : Nonzero) (ne : i ≠ j) : a.η ≤ ‖Y i.val - Y j.val‖ :=
    (le_mul_of_one_le_right hη.le (norm_one _ (sub_ne_zero.mpr
      (show i.val ≠ j.val from fun h => ne (Subtype.ext h))))).trans (sep _ _)
  have size : a.η ≤ a.η*(M:ℝ)/4 := by
    have q : (4:ℝ) ≤ M := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_left q hη.le]
  obtain ⟨fs,cap⟩ := Swap.image_sum a.w hη size (fun i : Nonzero => Y i.val) spacing 0 f far
  have sums : (fun v : Nonzero => V a (Y v.val)) = (fun v => f v+g v) := by
    funext v; simp only [f,g]; split <;> simp
  rw [sums,fs.tsum_add gs,eq,add_sub_cancel_right]
  exact cap

end Orient.Evo.Low
