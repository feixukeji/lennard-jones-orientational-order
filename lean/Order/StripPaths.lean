import Order.StripCurvature
import Order.PathFields

noncomputable section
open LJ Finset Filter
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def annulusEnergy (r : Run) (j : ℕ) :=
  let S := Ring (r.a.R j)
  ringEnergy r.a (r.U j) (r.spacing j) S ∘ restrict S

lemma annulus_finite (r : Run) (j : ℕ) :
    finiteEnergy (r.a.R j) (annulusEnergy r j) =
      ringEnergy r.a (r.U j) (r.spacing j) (Ring (r.a.R j)) := by
  funext X
  simp only [finiteEnergy,annulusEnergy,Function.comp_apply,restrict_extend]

private lemma half_bound {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}
    {x y : Seam} (hx : x ∈ (run a U).seams j p ν) (hy : y ∈ (run a U).seams j p ν)
    (i : Lattice) (m : i ∈ Ring (a.R j)) : ‖x.field i-y.field i‖ ≤ 2*size a j := by
  obtain ⟨lo,hi⟩ := annulus_mem.mp m
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hx.1.2.2.2.2.2.1 i (in_supplied lo hi))
    (hy.1.2.2.2.2.2.1 i (in_supplied lo hi)))

set_option maxHeartbeats 600000 in
theorem strip_paths (w : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j,
      (run a U).Input j → (run a U).Spaced j →
      ∀ n, n+1 ≤ last a j → 0 < width (a.R j) (n+1) → ∀ p ν (both : Bool),
      let r := run a U
      let R := a.R j
      ∀ x ∈ r.seams j p ν, ∀ y ∈ r.seams j p ν,
        nearPath a (r.spacing j) R x.field y.field (stripSign R (n+1) both) →
        Paths R (n+1) both (annulusEnergy r j) x.field y.field
          ((C/(width R (n+1):ℝ)^2*mass₂ (strips R (n+1) both) (x.field-y.field)+1)/6) := by
  obtain ⟨B,hb,curv⟩ := ring_curvature w
  obtain ⟨K,hk,rows⟩ := loss_rows hb
  refine ⟨6*K,by positivity,?_⟩
  filter_upwards [curv,strip_tails w hk] with a law tail
  intro num v U j hi sp n level hw p ν both r R x hx y hy near
  let F := ringEnergy a (r.U j) (r.spacing j) (Ring R)
  let s := stripSign R (n+1) both
  let V := halfDifference R x.field y.field
  let P := ((6*K/(width R (n+1):ℝ)^2*mass₂ (strips R (n+1) both) (x.field-y.field)+1)/6)
  let W (i k : Ring R) := B*decayKernel (k.val-i.val)
  have sym (i k) : W i k = W k i := by
    simp only [W,decayKernel,← neg_sub k.val i.val,Vib.pt_neg,norm_neg]
  have nn (i k) : 0 ≤ W i k := mul_nonneg hb.le (decay_nn _)
  have good (X : Ring R → Plane) (hX : ringClose a (r.spacing j) (Ring R) X) :
      SmoothAt F s V P X := by
    obtain ⟨sm,cv,off⟩ := law num v U j hi sp n hw both X hX
    refine ⟨sm.differentiableAt (by norm_num),
      (sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero,
      fun i k => sm.isSymmSndFDerivAt (by simp) (atom V i) (atom V k),cv,?_⟩
    have bound := rate_budget (both := both) (R := R) (n := n) hk
      (half_bound (a := a) (U := U) (j := j) (p := p) (ν := ν) hx hy) (tail num j _ level hw)
    exact (row_estimate s V (block F X V) W _ sym (rows R n hw both) nn (off V)).trans bound
  have eq : finiteEnergy R (annulusEnergy r j) = F := annulus_finite r j
  unfold Paths
  rw [eq]
  exact ⟨fun t ht z hz => good _ (near.1 t ht z hz),fun t ht z hz => good _ (near.2 t ht z hz)⟩

end Orient.Swap.Str
