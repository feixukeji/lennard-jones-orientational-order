import Orient.Swap.Str.Transfer

/-! Uniform choice of the two whitened strip coordinate systems. -/
noncomputable section
open Set Filter Orient.Concrete MeasureTheory
namespace Orient.Swap.Str

structure Coordinates (a : Params) (j k : ℕ) (both : Bool) where
  mesh_pos : 0 < mesh a (a.R j) k
  blocks : Finset (Finset Lattice)
  partition : Partition (strips (a.R j) k both) (mesh a (a.R j) k) blocks
  tested : ∀ D ∈ blocks, D ∈ rectangles a (a.R j) k
  prof : Profile (strips (a.R j) k both) (mesh a (a.R j) k)
  correct : prof.σ = sigma ∘ coord (a.R j) k both
  weight : prof.χ = chi ∘ coord (a.R j) k both
  white : White prof

def Ready (a : Params) := ∀ j n, n+1 ≤ last a j → ∀ both, Nonempty (Coordinates a j (n+1) both)

theorem ready (w : Window) : ∀ᶠ a in table w, Numeric a → Ready a := by
  obtain ⟨C,hc,hp⟩ := profile_lipschitz
  have knob : ∀ᶠ a in table w, 16*C ≤ a.Nstar := by
    apply table_iff.mpr
    refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
    filter_upwards [knobs_large (by decide : 12 < 26) (16*C)] with f hf
    exact .of_forall fun _ _ _ => hf.le.trans (Nat.le_ceil _)
  filter_upwards [knob,strip_uniform w] with a g t
  intro num j n le both
  obtain ⟨m,B,b,tests⟩ := t num j n le both
  let p := profile (C := C) ⟨hc,hp⟩ g m both
  obtain ⟨y⟩ := whiten p
  exact ⟨m,B,b,tests,p,rfl,rfl,y⟩

variable {a : Params} {j k n : ℕ} {both : Bool} {M : ℝ}

namespace Coordinates

variable (F : Coordinates a j k both)

lemma outputs (x y : Patch) :
    let w := F.white
    let pair := (w.project x,w.project y)
    mix w.multiplier pair = w.project (exchange (a.R j) k both x y) ∧
    mix (-w.multiplier) pair = w.project (exchange (a.R j) k both y x) := by
  simpa only [F.correct,exchange] using F.white.outputs x y

lemma lip (x y : Patch) :
    mass₂ (strips (a.R j) k both) (x-y) ≤ ‖F.white.project x-F.white.project y‖^2 := by
  rw [F.white.cost]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma wall (x y : Patch) (W : Lattice → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (m : 16*(∑ v ∈ strips (a.R j) k both, W v^4) ≤ (mesh a (a.R j) k:ℝ)^2*A^4) :
    ∑ v ∈ strips (a.R j) k both, W v*chi (coord (a.R j) k both v)*‖x v-y v‖^2 ≤
      A*‖F.white.project x-F.white.project y‖^2 := by
  rw [F.white.cost]
  simpa only [F.weight,Function.comp_apply,Pi.sub_apply] using
    strip_wall (Nat.cast_pos.mpr F.mesh_pos) F.partition F.prof W (x-y) ha m

def slice (sub : strips (a.R j) k both ⊆ region (a.R j) n)
    (L : Laws (region (a.R j) n) M) {H K : ℝ}
    (src : HasEntropy (L.source.map F.white.project) H)
    (ideal : HasEntropy (L.ideal.map F.white.project) K) :=
  F.white.slice (Nat.cast_pos.mpr F.mesh_pos) F.partition sub L src ideal

lemma cost {p : Period} {ν : Channel} {l : ℝ}
    (sub : strips (a.R j) k both ⊆ region (a.R j) n)
    (L : Laws (region (a.R j) n) M) {H K : ℝ}
    (src : HasEntropy (L.source.map F.white.project) H)
    (ideal : HasEntropy (L.ideal.map F.white.project) K)
    (hb : 0 < a.β) (hk : k ∈ Finset.Icc 1 (last a j))
    (pos : 0 < testSize a j k)
    (sel : ∀ᵐ z ∂L.source, ∃ X,
      regularity a j X (motion (a.R j) l p ν) ≠ 0 ∧
      z = cut (region (a.R j) n) (field a j l p ν X))
    {C : ℝ} (avg : ∀ D ∈ F.blocks, (∫ z, ‖mean D z‖^2 ∂L.ideal) ≤ C) :
    (F.slice sub L src ideal).base ≤
      (strips (a.R j) k both).card * (400*a.β*(testSize a j k)^2 + 100*C) := by
  have := L.ps
  have := L.pi
  have s : BoundedOn L.source (strips (a.R j) k both) M :=
    L.bs.mono fun _ hx i hi => hx i (sub hi)
  have t : BoundedOn L.ideal (strips (a.R j) k both) M :=
    L.bi.mono fun _ hx i hi => hx i (sub hi)
  have u : (∫ z, averages F.blocks z ∂L.source) ≤
      400*(strips (a.R j) k both).card*a.β*(testSize a j k)^2 := by
    refine (integral_mono_ae (avg_int F.partition s) (integrable_const
      (400*(strips (a.R j) k both).card*a.β*(testSize a j k)^2)) ?_).trans_eq (by simp)
    filter_upwards [sel] with z hz
    obtain ⟨X,reg,rfl⟩ := hz
    exact old_averages pos reg hk F.partition F.tested sub (Finset.filter_subset ..) hb
  exact (add_le_add u (expected_averages F.partition t avg)).trans_eq (by ring)

end Coordinates
end Orient.Swap.Str
