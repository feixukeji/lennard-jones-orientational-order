import Order.PairJets
import Orient.Swap.Images
import Orient.Evo.Linear
import Order.GasEnergyBounds

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo

def gasEnergy (w : Window) : Correction
  | some p, Y => p.energy w.m w.n (points Y)
  | none, Y => (1/2:ℝ) * ∑ x ∈ Y, ∑ y ∈ Y.erase x, Gen.V w.m w.n ‖x.1-y.1‖

namespace Gas
open Thin
open scoped ContDiff
variable {η : ℝ} {w : Window} {k : ℕ} {x : Args k}

private lemma plane_eq (w : Window) (X : Cloud) :
    gasEnergy w none X = (1/2:ℝ) * ∑ a ∈ X, ∑ b ∈ X, Gen.V w.m w.n ‖a.1-b.1‖ := by
  rw [gasEnergy]
  refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
  rw [Finset.sum_erase_eq_sub ha,sub_self,norm_zero,Swap.V_zero,sub_zero]

private lemma invariant (w : Window) (X : Cloud) (g : Plane ≃ᵢ Plane) :
    gasEnergy w none (X.image fun a => (g a.1,a.2)) = gasEnergy w none X := by
  have inj : Function.Injective (fun a : Plane × Bits => (g a.1,a.2)) :=
    fun _ _ h => Prod.ext (g.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rw [plane_eq,plane_eq]
  simp only [Finset.sum_image inj.injOn,← dist_eq_norm,g.dist_eq]

private lemma empty (w : Window) (q : Option Period) : gasEnergy w q ∅ = 0 := by
  cases q with
  | none => simp [gasEnergy]
  | some p =>
    have : IsEmpty (p.central (points ∅)) := by
      refine ⟨fun x => ?_⟩
      have y := x.property.1
      simp [points] at y
    simp [gasEnergy,Period.energy]

private lemma period_pair (K : Kernel w η) {p : Period} (hL : η ≤ p.L)
    (hx : ∀ i j, i ≠ j → η < sepDist p (x i) (x j)) (i j : Fin k) :
    Swap.potential w p (p.wrap (x i)) (p.wrap (x j)) = K.field p (x i-x j) := by
  have e (a : Plane) : p.wrap a = a-p.shift (p.index a) := wrap_fold p a
  rw [e,e,Swap.potential_shift,Swap.potential_sym]
  refine tsum_congr fun v => ?_
  change Gen.V w.m w.n ‖x i+p.shift v-x j‖ = K.f (x i-x j+p.shift v)
  rw [add_sub_right_comm]
  by_cases ne : i = j
  · subst j
    rw [sub_self,zero_add]
    by_cases hv : v = 0
    · rw [hv,p.shift_zero,norm_zero,Swap.V_zero,K.zero]
    exact (K.exact' _ (hL.trans (Swap.shift_large p hv))).symm
  exact (K.exact' _ ((hx i j ne).le.trans (p.sep_le _ _ _))).symm

private lemma sector_period (K : Kernel w η) (hη : 0 < η) {p : Period} (hL : η ≤ p.L)
    (hx : ∀ i j, i ≠ j → η < sepDist p (x i) (x j))
    (σ : Fin k → Bits) (A : Finset (Fin k)) :
    sector p (gasEnergy w) σ x A = total (K.field p) x A := by
  let g := fun i => (p.wrap (x i),σ i)
  have h (i j) (ne : i ≠ j) : η < sepDist p (g i).1 (g j).1 :=
    (hx i j ne).trans_eq (p.sep_wrap _ _).symm
  have inj : Function.Injective g := by
    intro i j e
    by_contra ne
    have hh := h i j ne
    rw [e,p.sep_self] at hh
    exact hη.not_ge hh.le
  have hs : separated p η (A.image g) := by
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact h i j fun e => ne (congrArg g e)
  have dom : ∀ a ∈ A.image g, a.1 ∈ p.domain := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (p.wrap_spec _).1
  change p.energy w.m w.n (points (A.image g)) = _
  rw [Swap.period_energy w hη hs hL dom,total_eq]
  simp only [Swap.row,Finset.sum_image inj.injOn]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => period_pair K hL hx i j)

private lemma sector_plane (K : Kernel w η) (hη : 0 < η)
    (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖)
    (σ : Fin k → Bits) (A : Finset (Fin k)) :
    sector none (gasEnergy w) σ x A = total (K.field none) x A := by
  have inj : Function.Injective (fun i => (x i,σ i)) := by
    intro i j e
    by_contra ne
    have h := hx i j ne
    rw [(Prod.mk.inj e).1,sub_self,norm_zero] at h
    exact hη.not_ge h.le
  change gasEnergy w none (A.image fun i => (x i,σ i)) = _
  rw [plane_eq,total_eq]
  simp only [Finset.sum_image inj.injOn,Kernel.field]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases e : i = j
  · rw [e,sub_self,norm_zero,Swap.V_zero,K.zero]
  exact (K.exact' _ (hx i j e).le).symm

-- Equality on a neighbourhood, simultaneously on every face, allows
-- arbitrary interleavings of deletion and coordinate differentiation.
lemma model (K : Kernel w η) (hη : 0 < η) {q : Option Period}
    (hq : ∀ p, q = some p → 10+η ≤ p.L)
    (hx : ∀ i j, i ≠ j → η < sepDist q (x i) (x j)) (σ : Fin k → Bits) :
    sector q (gasEnergy w) σ =ᶠ[𝓝 x] total (K.field q) := by
  cases q with
  | none =>
    filter_upwards [(plane_open η k).mem_nhds hx] with y hy
    exact funext (sector_plane K hη hy σ)
  | some p =>
    filter_upwards [(sector_open η p k).mem_nhds hx] with y hy
    exact funext (sector_period K hη (by linarith [hq p rfl] : η ≤ p.L) hy σ)

lemma regular (K : Kernel w η) (hη : 0 < η) :
    Regular η (10+η) (gasEnergy w) := by
  refine ⟨empty w,fun X _ => invariant w X,fun q hq k x σ hx => ?_⟩
  have sm := smooth_total (K.field_smooth (long_period hη hq)) (Finset.univ : Finset (Fin k))
  refine (sm.contDiffAt.of_le (by split <;> simp)).congr_of_eventuallyEq ?_
  exact (model K hη hq hx σ).mono fun _ e => congrFun e _

end Gas

open Gas in
theorem gas_energy (w : Window) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ Regular η (10+η) (gasEnergy w) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 7 → opBound η (10+η) (gasEnergy w) k C) ∧
      volBound η (10+η) (gasEnergy w) C := by
  obtain ⟨K⟩ := kernel w hη
  obtain ⟨A,hA,op⟩ := K.operations hη
  obtain ⟨B,_,vol⟩ := K.comparison hη
  refine ⟨max A B,lt_max_of_lt_left hA,regular K hη,?_,?_⟩
  · intro r hr hr' q hq k x σ o ho
    have h : ∀ p, q = some p → 10+η ≤ p.L := by
      rintro p rfl
      exact hq
    rw [mixed_congr (model K hη h ho.1 σ)]
    exact (op r hr (Nat.le_succ_of_le hr') q h k x ho.1 o).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (tree_nn q x o))
  intro p hL z r hR k x σ o ball hx
  have hs := near_sep hR ball hx
  have h : ∀ a, some p = some a → 10+η ≤ a.L := by
    intro a e
    rwa [← Option.some.inj e]
  rw [mixed_congr (model K hη h hs σ),
    mixed_congr (model K hη (q := none) (by simp) hx σ)]
  exact (vol p hL z r hR k x o ball hs).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (Even.pow_nonneg (by decide : Even 4) _))

-- For a seventh-order operation on the pair energy the additional
-- insertion in the changed cloud still fits the smooth pair kernel.
open Gas in
theorem gas_insertion (w : Window) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 8 →
      opBound η (10+η) (gasEnergy w) k C false := by
  obtain ⟨K⟩ := kernel w hη
  obtain ⟨A,hA,op⟩ := K.operations hη
  refine ⟨A,hA,?_⟩
  rintro r hr hr' (_|p) hp
  · contradiction
  intro k x σ o ho
  have h : ∀ a, some p = some a → 10+η ≤ a.L := by rintro _ e; cases e; exact hp
  rw [mixed_congr (model K hη h ho.1 σ)]
  exact op r hr hr' p h k x ho.1 o

end Orient.Evo
