import Order.ContourEdges
import Order.DeformedWind
import Order.OldOrientation
import Order.OldPatch
import Order.OldLabels

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

lemma old_contour {R : ℕ} {l θ : ℝ} {t : Plane} {W : Patch}
    (hr : 4 ≤ R) (hl : 0 < l) :
    let d := fun v => W v-(t+rotP θ (triPoint l v))
    (∀ u ∈ extend (patch R true), ‖d u‖ ≤ l*R/10000) →
    (∀ v : Lattice, 4*R ≤ rad v → rad v ≤ 6*R → ∀ k : Fin 6,
      ‖d (v+eu k)-d v‖ ≤ l/1000) →
    (∀ u ∈ extend (patch R true), inside (5*R) W (W u) ↔ rad u < 5*R) ∧
    0 < ∑ v ∈ Concrete.boundary (5*R), Local.cross (W v) (W (Concrete.next v)) := by
  intro d pos edge
  have h : 0 < 5*R := by omega
  have diff (v u) : W v-W u-rotP θ (triPoint l (v-u)) = d v-d u := by
    unfold d
    rw [← triPoint_sub,map_sub]
    abel
  constructor
  · intro u hu
    exact deformed_wind (θ := θ) h hl fun v hv => by
      rw [diff]
      exact contour_edges hr hl pos edge hv hu
  apply old_orientation (c := t) (θ := θ) h hl
  · intro v hv
    have e := Swap.boundary_iff.mp hv
    rw [sub_sub,Nat.cast_mul,Nat.cast_ofNat]
    exact (pos v (Swap.in_extended (Swap.in_patch (by omega) (by omega)))).trans
      (by linarith only [mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) R)])
  intro v hv
  have e := Swap.boundary_iff.mp hv
  obtain ⟨k,hk⟩ := Swap.next_spoke v
  rw [diff,hk]
  exact (edge v (by omega) (by omega) k).trans (by linarith)

lemma fitted_contour {a : Params} {i : ℕ} {l : ℝ} {p : Period} {ν : Channel} {W P : Patch}
    (hr : LargeR a) (hb : 0 < a.b) (hl : 0 < l)
    (edge : a.c₁*a.τ ≤ l/1000)
    (dist : a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ) ≤ l*a.R i/10000)
    (size : 10*a.b+2*(a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ))/2^(a.topBit i) ≤ a.c₁*a.τ)
    (pass : marginOK a i P) (agree : ∀ v ∈ extend (patch (a.R i) true), W v = P v)
    (pos : ∀ v ∈ extend (patch (a.R i) true),
      ‖(W-motion (a.R i) l p ν) v‖ ≤ a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ)) :
    let R := a.R i
    (∀ u ∈ extend (patch R true), inside (5*R) W (W u) ↔ rad u < 5*R) ∧
    0 < ∑ v ∈ Concrete.boundary (5*R), Local.cross (W v) (W (Concrete.next v)) := by
  intro R
  let T := motion R l p ν
  have eq (v) (hv : v ∈ extend (patch R true)) : (W-T) v = (P-T) v := by
    rw [Pi.sub_apply,Pi.sub_apply,agree _ hv]
  have small (u) (hu : u ∈ patch R true) :
      ‖(P-T) u‖ ≤ a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ) := by
    rw [← eq _ (Swap.in_extended hu)]
    exact pos _ (Swap.in_extended hu)
  have hR : 4 ≤ R := by
    have t := small_bit (i := i) hr (Nat.zero_le _)
    unfold R
    omega
  apply old_contour (θ := angle R p ν) (t := centre R p ν) hR hl
    (fun u hu => (pos u hu).trans dist)
  intro v lo hi k
  have hv : v ∈ patch R true := Swap.in_patch (by omega) (by omega)
  have hk : v+eu k ∈ extend (patch R true) :=
    mem_union_right _ (mem_image.mpr ⟨(v,k),mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩)
  change ‖(W-T) (v+eu k)-(W-T) v‖ ≤ _
  rw [eq _ hk,eq _ (Swap.in_extended hv),norm_sub_rev]
  exact (edge_plateau hb hr size (motion_affine _ _ _ _) pass small v hv
    (by change 9*R ≤ _; omega) (by change _ ≤ 61*R+10; omega) k).trans edge

end Orient.Rec
