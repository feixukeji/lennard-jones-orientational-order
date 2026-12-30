import Order.VolumeSelectionSupport
import Order.VolumeCompletionLabels

/-! Reindex the collar and all six spokes on both tested patches. The
old tests that use the polar angle are multiplied by the fitting cutoff. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume.Selection
open Concrete Swap.End StarTransport

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z : Plane}
  {X C A : Cloud} {e : Plane ≃ᵢ Plane} {b o : Bool} {f F G : Patch}

def collar (a : Params) (j : ℕ) (o : Bool) (z : Plane) (F : Patch) :=
  ∏ v ∈ (patch (a.R j) o).filter (· ∈ band a j), cap (K₀ a*a.R j) ‖F v-z‖

lemma collar_eq (eq : ∀ v ∈ extend (patch (a.R j) o), G (axis b v) = e (F v)) (z : Plane) :
    collar a j o (e z) G = collar a j o z F := by
  unfold collar
  refine Fit.prod_axis (b := b) ?_ fun v hv => ?_
  · intro v hv
    rw [Finset.mem_filter,axis_patch,axis_band]
    exact Finset.mem_filter.mp hv
  rw [eq _ (Finset.mem_union_left _ (Finset.mem_filter.mp hv).1),norm_image]

def stars (R : ℕ) (o : Bool) (l lo hi : ℝ) (p : Period) (X : Cloud) (F : Patch) :=
  ∏ v ∈ patch R o, Concrete.star (Concrete.support p (down p X)) l lo hi 1.3
    (F v) (fun i => F (v+eu i))

lemma stars_eq (d : FlowLocal.Data a U j p) (d' : FlowLocal.Data a U j q)
    (he : handed e b) (hp : Placed p z X) (hq : Placed q (e z) (act e X))
    (near : ∀ v ∈ extend (patch (a.R j) o), ‖F v-z‖ ≤ 35*K₀ a*a.R j)
    (eq : ∀ v ∈ extend (patch (a.R j) o), G (axis b v) = e (F v)) (lo hi : ℝ) :
    stars (a.R j) o ((run a U).spacing j) lo hi q (act e X) G =
      stars (a.R j) o ((run a U).spacing j) lo hi p X F := by
  unfold stars
  refine Fit.prod_axis (b := b) (fun _ hv => (axis_patch b).mpr hv) fun v hv => ?_
  have m : v ∈ extend (patch (a.R j) o) := Finset.mem_union_left _ hv
  have nbr : (fun i => G (axis b v+eu i)) = fun i => e (F (v+eu (spoke b i))) := by
    funext i
    rw [← eq _ (Swap.spoke_mem hv _),axis_add,axis_eu,spoke_inv]
  have close : ‖e (F v)-e z‖ ≤ 35*K₀ a*a.R j := (norm_image e _ _).trans_le (near _ m)
  rw [eq v m,nbr,site_star d' hq close,site_star d hp (near _ m),points_image]
  exact star_image he (pointsOf X) _ lo hi 1.3 (F v) (fun i => F (v+eu i))

def Regularity (a : Params) (j : ℕ) :=
  ∀ (e : Plane ≃ᵢ Plane) (b : Bool) (X Y T W : Patch),
    (∀ i ∈ extend (patch (a.R j) true), Y (axis b i) = e (X i)) →
    (∀ i, W (axis b i) = e (T i)) →
    regularity a j Y W = regularity a j X T

def oldTests (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (X : Cloud) (F : Patch) :=
  let R := a.R j
  let t := centre R p ν
  regularity a j F (motion R l p ν) * (Swap.Jet.OldTest.fitCap l (matrix R p ν) *
    cap (a.cz*R) ‖ν.1-t‖ * (1-clients a j l p ν.1 t X))

lemma match_view (hp : Placed p z (C ∪ A)) (hq : Placed q (e z) (act e (C ∪ A)))
    (lab : f ∈ labels a j C) (b : Bool) :
    fitMatch a j p q (Volume.view a j p z C f)
      (Volume.view a j q (e z) (act e C) (twist a j e b f)) e b :=
  ⟨rfl,fun _ hv => view_axis (hp.sub Finset.subset_union_left)
    (hq.sub (act_sub e Finset.subset_union_left)) b lab hv⟩

lemma old_eq (d : FlowLocal.Data a U j p) (d' : FlowLocal.Data a U j q)
    (reg : Regularity a j) (he : handed e b) (hp : Placed p z (C ∪ A))
    (hq : Placed q (e z) (act e (C ∪ A))) (lab : f ∈ labels a j C)
    (eq : ∀ v ∈ extend (patch (a.R j) true), G (axis b v) = e (F v)) :
    let l := (run a U).spacing j
    oldTests a j l q (Volume.view a j q (e z) (act e C) (twist a j e b f)) (act e (C ∪ A)) G =
      oldTests a j l p (Volume.view a j p z C f) (C ∪ A) F := by
  intro l
  let ν := Volume.view a j p z C f
  let μ := Volume.view a j q (e z) (act e C) (twist a j e b f)
  have hr : 1000 ≤ a.R j := by have := d.size.big; omega
  have m : fitMatch a j p q ν μ e b := match_view hp hq lab b
  obtain ⟨center,fit,move⟩ := fit_image he hr d.size.pos m
  change oldTests a j l q μ (act e (C ∪ A)) G = oldTests a j l p ν (C ∪ A) F
  unfold oldTests
  dsimp only
  rw [center,fit,show μ.1 = e z from rfl,show ν.1 = z from rfl,norm_image]
  by_cases off : Swap.Jet.OldTest.fitCap l (matrix (a.R j) p ν) = 0
  · rw [off]; simp only [zero_mul,mul_zero]
  rw [reg e b F G _ _ eq (move off)]
  let t := centre (a.R j) p ν
  by_cases far : cap (a.cz*a.R j) ‖z-t‖ = 0
  · rw [far]; simp only [mul_zero,zero_mul]
  have pos := d.size.τ.cz.1
  have rp := d.pos
  have offset : ‖z-t‖ ≤ 2*a.R j :=
    (Swap.cap_support (by positivity) far).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Nat.cast_nonneg _) d.size.τ.cz.2)
        (by norm_num))
  rw [clients_image d d' hp hq offset]

end Orient.Evo.Volume.Selection
