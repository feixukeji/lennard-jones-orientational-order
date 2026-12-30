import Order.VolumeSelectionTests

/-! Work on the whole patch space, extending the chart summand by zero.
The patch transformation keeps every unused coordinate unchanged. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.Selection
open Concrete Swap.End Swap.Jet

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z : Plane}
  {C A : Cloud} {e : Plane ≃ᵢ Plane} {b o : Bool} {f F : Patch}

def patchEquiv (R : ℕ) (o : Bool) (e : Plane ≃ᵢ Plane) (b : Bool) : Patch ≃ Patch where
  toFun := patchImage R o e b
  invFun := patchImage R o e.symm b
  left_inv := patchImage_inverse R o e b
  right_inv := patchImage_inverse R o e.symm b

def piece (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane)
    (C A : Cloud) (f : Patch) (o : Bool) :=
  (completions a j p (Volume.view a j p z C f) (down p A) o).indicator
    (chartTerm a l j p (Volume.view a j p z C f) (down p A) o)

lemma as_sum (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane)
    (C A : Cloud) (f : Patch) (o : Bool) :
    Concrete.weight a l j p (Volume.view a j p z C f) (down p A) o =
      max 0 (∑' F, piece a l j p z C A f o F) := by
  unfold piece
  rw [← _root_.tsum_subtype]
  exact Swap.Jet.weight_eq ..

lemma expand (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane)
    (C A : Cloud) (f : Patch) (o : Bool) (F : Patch) :
    let ν := Volume.view a j p z C f
    chartTerm a l j p ν (down p A) o F = collar a j o z F *
      stars (a.R j) o (l j) (if o then a.τ/2 else a.τ/10) (if o then a.τ else a.τ/8) p (C ∪ A) F *
      (if o then oldTests a j (l j) p ν (C ∪ A) F else 1) := by
  intro ν
  cases o <;> simp only [stars,oldTests,clients,down_union] <;> rfl

lemma chart_eq (d : FlowLocal.Data a U j p) (d' : FlowLocal.Data a U j q)
    (reg : Regularity a j) (he : handed e b) (hp : Placed p z (C ∪ A))
    (hq : Placed q (e z) (act e (C ∪ A))) (lab : f ∈ labels a j C)
    (live : Stable.Active a (run a U).spacing j p (Volume.view a j p z C f) (down p A) o F) :
    let l := (run a U).spacing
    chartTerm a l j q (Volume.view a j q (e z) (act e C) (twist a j e b f))
        (down q (act e A)) o (patchImage (a.R j) o e b F) =
      chartTerm a l j p (Volume.view a j p z C f) (down p A) o F := by
  intro l
  have near (v) (hv : v ∈ extend (patch (a.R j) o)) : ‖F v-z‖ ≤ 35*K₀ a*a.R j :=
    live.radius hv
  have eq (v) (hv : v ∈ extend (patch (a.R j) o)) :
      patchImage (a.R j) o e b F (axis b v) = e (F v) := patchImage_axis e b F hv
  have last :
      (if o then oldTests a j (l j) q (Volume.view a j q (e z) (act e C) (twist a j e b f))
        (act e (C ∪ A)) (patchImage (a.R j) o e b F) else 1) =
      (if o then oldTests a j (l j) p (Volume.view a j p z C f) (C ∪ A) F else 1) := by
    cases o
    · simp
    exact old_eq d d' reg he hp hq lab eq
  rw [expand,expand,← act_union,collar_eq eq z,stars_eq d d' he hp hq near eq,last]

lemma active (d : FlowLocal.Data a U j p)
    (nz : piece a (run a U).spacing j p z C A f o F ≠ 0) :
    Stable.Active a (run a U).spacing j p (Volume.view a j p z C f) (down p A) o F := by
  have m : F ∈ completions a j p (Volume.view a j p z C f) (down p A) o :=
    Classical.byContradiction fun bad => nz (indicator_of_notMem bad _)
  rw [piece,indicator_of_mem m] at nz
  exact ⟨d.size,d.small,d.long,d.valid.2.2.1,m,nz⟩

end Orient.Evo.Volume.Selection
