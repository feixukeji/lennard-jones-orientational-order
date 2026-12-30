import Orient.Swap.Str.Means
import Orient.Swap.Str.Columns
import Orient.Swap.Str.Pointwise

/-! Use the same conditioning for every tested rectangle and both
exchanges. The readout is in the scaled displacement coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {a : Params} {j n k d : ℕ} {both : Bool} {G : Gibbs d}
  {c D : ℝ} {A : Set (Vec d)}

structure Ideal (a : Params) (j : ℕ) (G : Gibbs d) (c : ℝ) where
  read : Vec d → Patch
  meas : Measurable read
  integrable : ∀ v i, Integrable (fun x => read x v i) G.P
  center : ∀ v i, (∫ x, read x v i ∂G.P) = 0
  dominates : ∀ x y, control (a.R j) (read x-read y) ≤ ‖x-y‖^2
  strong : G.Strong c

namespace Ideal
variable (Y : Ideal a j G c)

lemma cut_means {B : Finset Lattice} (s : B ⊆ region (a.R j) n) (z : Patch) :
    mean B (cut (region (a.R j) n) z) = mean B z := by
  rw [mean,mean,Finset.sum_congr rfl (fun i hi => show cut (region (a.R j) n) z i = z i
    from ite_eq_left (s hi))]

lemma centered (B : Finset Lattice) (i : Fin 2) :
    Integrable (fun x => mean B (Y.read x) i) G.P ∧
      (∫ x, mean B (Y.read x) i ∂G.P) = 0 := by
  have f (v : Lattice) (_ : v ∈ B) := Y.integrable v i
  have e (x) : mean B (Y.read x) i = (B.card:ℝ)⁻¹ * ∑ v ∈ B, Y.read x v i := by
    simp [mean]
  simp_rw [e]
  exact ⟨(integrable_finsetSum _ f).const_mul _,by
    rw [integral_const_mul,integral_finsetSum _ f,Finset.sum_eq_zero
      (fun v _ => Y.center v i),mul_zero]⟩

lemma control_region (n R : ℕ) (x y : Patch) :
    diff (region R n) (cut (region R n) x,cut (region R n) y) ≤ control R (x-y) := by
  refine (restrict_diff ?_ x y).trans (le_add_of_nonneg_left (sq_nonneg _))
  intro i hi
  have t := (annulus_mem.mp (Finset.mem_filter.mp hi).1).2
  rw [around_iff,sub_zero]
  omega

def reference (L : FieldLaws a j n) (ma : MeasurableSet A) (half : (1:ℝ)/2 ≤ G.P.real A)
    (eq : (cond G.P A).map (cut (region (a.R j) n) ∘ Y.read) = L.ideal) :
    Reference L c G.Z :=
  G.reference L Y.strong _ ((cut_meas _).comp Y.meas) (fun x y =>
    (control_region n _ (Y.read x) (Y.read y)).trans (Y.dominates x y)) ma half eq

theorem averages (mt : MidpointTransport) (hc : 0 < c) (hd : Dual a.Nstar D)
    (hb : 8*series 1*D/c ≤ a.β*a.lam^2)
    (F : Coordinates a j (k+1) both)
    (sub : strips (a.R j) (k+1) both ⊆ region (a.R j) n)
    (half : (1:ℝ)/2 ≤ G.P.real A) :
    ∀ B ∈ F.blocks,
    (∫ z, ‖mean B z‖^2 ∂(cond G.P A).map (cut (region (a.R j) n) ∘ Y.read)) ≤
      a.β*a.lam^2*(1+(↑(k+1:ℕ):ℝ)) := by
  intro B hB
  let t := 1+(↑(k+1:ℕ):ℝ)
  have dt := zero_lt_one.trans_le hd.1
  have b : 0 < t := by unfold t; positivity
  have mm (U : Finset Lattice) : Measurable (mean U) := by unfold mean; fun_prop
  have m : Measurable (fun z => ‖mean B z‖^2) := ((mm B).norm.pow_const 2)
  rw [integral_map ((cut_meas _).comp Y.meas).aemeasurable m.aestronglyMeasurable]
  simp only [Function.comp_apply,cut_means ((F.partition.sub hB).trans sub)]
  have bound (x y) : ‖mean B (Y.read x)-mean B (Y.read y)‖^2 ≤ D*t*‖x-y‖^2 := by
    rw [← means_sub]
    exact (rectangle_dual F hd hB _).trans (mul_le_mul_of_nonneg_left
      (Y.dominates x y) (by positivity))
  refine (plane_mean mt hc Y.strong ((mm B).comp Y.meas) (fun i => (Y.centered B i).1)
    (fun i => (Y.centered B i).2) (mul_pos dt b) bound half).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hb b.le)

end Ideal

lemma average_scale (w : Window) (c : ℝ) : ∀ᶠ a in table w,
    ∃ D, Dual a.Nstar D ∧ 8*series 1*D/c ≤ a.β*a.lam^2 := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 18 < 26) 0] with g h
  obtain ⟨D,p,e⟩ := log_level ⌈g 12⌉₊
  filter_upwards [eventually_ge_atTop (8*series 1*D/c/((g 18)⁻¹)^2)] with β hb
  exact fun _ _ => ⟨D,⟨p,e⟩,(div_le_iff₀ (by positivity : 0 < ((g 18)⁻¹)^2)).mp hb⟩

end Orient.Swap.Str
