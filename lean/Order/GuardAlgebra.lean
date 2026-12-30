import Order.GuardSums
import Order.MovePhi

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l L : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {U : Correction}

lemma change_affine (mar : Margin a (l/2)) (reg : Regular a.η L U)
    (hb : 5 ≤ listRadius a) (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (θ : G.Angles) (n : ℕ) :
    ∃ f : InputVec b →L[ℝ] ℝ, ∀ z,
      energyDelta (G.toFrames θ) (G.lists false a U n) (G.lists true a U n) z =
        -(G.changeTotal a U θ n z)/6 + f z := by
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have good (i) : Good l a.analytic (lifted b p y) (p.wrap (y i)) := by
    rw [← G.ext.positions i]
    exact G.ext.good _
  have each (k : ℕ) (s : G.Sites) (hs : s ∈ G.core (listRadius a) k) :
      ∃ f : InputVec b →L[ℝ] ℝ, ∀ z,
        G.item false a U k s ((flatten b).symm z) - G.item true a U k s (axesBack (G.toFrames θ) z) =
          -G.changeList a U θ k s z + f z := by
    have sep (phys : Bool) := (G.core_geometry hl hb tc fixed good hq hs phys).2
    have affine (phys : Bool) := Mod.difference_affine mar reg
      (V := offsets (listRadius a*2^k)) (by simp [offsets_iff]) (sep phys)
      (G.reference_zero phys s) (fun u => G.diff phys u s) (fun u => G.diff_zero phys u s)
      (G.diff_smooth phys s) (fun u v t => funext (G.diff_linear phys u v t s)) k
    obtain ⟨f,hf⟩ := affine false
    obtain ⟨g,hg⟩ := affine true
    refine ⟨f.comp (flatten b).symm.toContinuousLinearMap - g.comp (axesBack (G.toFrames θ)),
      fun z => ?_⟩
    have chart : triPoint l + G.chartError θ s = G.localAxes θ s ∘ G.reference true s := by
      rw [chartError,add_sub_cancel]
      rfl
    have rot := Mod.difference_rotate mar reg (sep true) (G.reference_zero true s)
      (G.diff_zero true (axesBack (G.toFrames θ) z) s) (G.localAxes θ s) k
    rw [item,item,hf,hg]
    simp only [changeList,chart,G.moved_read,G.natural_read,rot,
      show G.reference false s = triPoint l from rfl,sub_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
    abel
  choose! f hf using each
  refine ⟨(6:ℝ)⁻¹ • ∑ k ∈ range n, ∑ s ∈ G.core (listRadius a) k, f k s, fun z => ?_⟩
  simp only [energyDelta,lists,layer,changeTotal,smul_apply,smul_eq_mul,_root_.sum_apply,
    inv_mul_eq_div,← sub_div,← add_div,← sum_sub_distrib,← sum_neg_distrib,← sum_add_distrib]
  exact congrArg (fun x : ℝ => x/6) (sum_congr rfl fun k _ =>
    sum_congr rfl fun s hs => hf k s hs z)

end Orient.Vib.Pinned.Net
