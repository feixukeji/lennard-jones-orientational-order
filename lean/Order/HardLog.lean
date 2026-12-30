import Order.SeamMasks
import Order.ShellBand

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

def pairLog (η : ℝ) (p : Option Period) (x y : Plane × Bits) :=
  log (step01 ((sepDist p x.1 y.1-η)/η))

def hardLog (η : ℝ) (p : Option Period) (X : Cloud) :=
  (∑ x ∈ X, ∑ y ∈ X.erase x, pairLog η p x y)/2

private lemma log_steps {η : ℝ} {p : Period} {X : Cloud} {Y : Plane × Bits → Cloud}
    (ne : (∏ x ∈ X, ∏ y ∈ Y x, step01 ((sepDist p x.1 y.1-η)/η)) ≠ 0) :
    log (∏ x ∈ X, ∏ y ∈ Y x, step01 ((sepDist p x.1 y.1-η)/η)) =
      ∑ x ∈ X, ∑ y ∈ Y x, pairLog η p x y := by
  have rows := Finset.prod_ne_zero_iff.mp ne
  rw [Real.log_prod rows]
  exact Finset.sum_congr rfl fun x hx => Real.log_prod (Finset.prod_ne_zero_iff.mp (rows x hx))

lemma hard_log {η : ℝ} {p : Period} {X : Cloud} (ne : hardFactor η p X ≠ 0) :
    log (hardFactor η p X) = hardLog η p X := by
  unfold hardFactor at ne ⊢
  rw [Real.log_sqrt (Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => (step_range _).1), hardLog]
  congr 1
  apply log_steps (Y := fun x => X.erase x)
  intro e
  exact ne (by rw [e, Real.sqrt_zero])

private lemma hard_full (η : ℝ) (p : Option Period) (X : Cloud) :
    hardLog η p X = (∑ x ∈ X, ∑ y ∈ X, pairLog η p x y)/2 := by
  unfold hardLog
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_erase X ?_
  have zero : sepDist p x.1 x.1 = 0 := by
    cases p with
    | none => simp [sepDist]
    | some b => exact b.sep_self _
  rw [pairLog, zero, step_zero, Real.log_zero]
  by_cases h : η = 0
  · simp [h]
  rw [zero_sub, neg_div, div_self h]
  norm_num

private lemma hard_increment {A C : Cloud} (η : ℝ) (p : Period) (dis : Disjoint A C) :
    hardLog η p (A ∪ C) - hardLog η p C =
      hardLog η p A + ∑ x ∈ A, ∑ y ∈ C, pairLog η p x y := by
  have swap : (∑ y ∈ C, ∑ x ∈ A, pairLog η p y x) =
      ∑ x ∈ A, ∑ y ∈ C, pairLog η p x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [pairLog, pairLog, p.sep_symm]
  simp only [hard_full, Finset.sum_union dis, Finset.sum_add_distrib, swap]
  ring

lemma cross_log {r : Run} {p : Period} {C A : Cloud} (dis : Disjoint C A)
    (ne : r.crossFactor p C A ≠ 0) :
    log (r.crossFactor p C A) = hardLog r.a.η p (C ∪ A) - hardLog r.a.η p C := by
  unfold Run.crossFactor at ne ⊢
  obtain ⟨ha, hc⟩ := mul_ne_zero_iff.mp ne
  rw [Real.log_mul ha hc, hard_log ha, Finset.union_comm, hard_increment _ _ dis.symm]
  exact congrArg _ (log_steps (Y := fun _ => C) hc)

private lemma hard_local {η d : ℝ} {p : Period} {A C F : Cloud}
    (hη : 0 < η) (hd : 2*η ≤ d) (dis : Disjoint A (C ∪ F))
    (far : ∀ x ∈ A, ∀ y ∈ F, d ≤ sepDist p y.1 x.1) :
    hardLog η p (A ∪ (C ∪ F)) - hardLog η p (C ∪ F) =
      hardLog η p (A ∪ C) - hardLog η p C := by
  rw [hard_increment _ _ dis, hard_increment _ _ (dis.mono_right Finset.subset_union_left)]
  congr 1
  refine Finset.sum_congr rfl fun x hx => Eq.symm (Finset.sum_subset Finset.subset_union_left ?_)
  intro y hy out
  have dist := far x hx y ((Finset.mem_union.mp hy).resolve_left out)
  rw [pairLog, p.sep_symm, step_one, Real.log_one]
  exact (one_le_div hη).mpr (by linarith only [dist, hd])

private lemma hard_up {η d L : ℝ} {s : Parts} {p : Period} {z : Plane}
    (h : Layout s p z η d L) (hp : 100*L ≤ p.L) {X : Cloud} (sub : X ⊆ s.base) :
    hardLog η none (up p z X) = hardLog η p X := by
  have dom (x) (hx : x ∈ X) : x.1 ∈ p.domain :=
    h.dom x (by rw [← s.base_union]; exact Finset.mem_union_left _ (sub hx))
  have small (x) (hx : x ∈ X) : ‖liftAt p z x.1-z‖ ≤ 9*L :=
    h.small (liftAt p z x.1,x.2) (Finset.mem_image.mpr ⟨x,sub hx,rfl⟩)
  rw [hard_full, hard_full, up, Finset.sum_image (up_inj dom)]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_image (up_inj dom)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have size : 2*‖liftAt p z x.1-liftAt p z y.1‖ ≤ p.L := by
    have tri := norm_sub_le_norm_sub_add_norm_sub (liftAt p z x.1) z (liftAt p z y.1)
    rw [norm_sub_rev z] at tri
    linarith only [tri, small x hx, small y hy, hp, p.pos]
  have dist := Rec.short_sep (p := p) size
  rw [← p.sep_wrap, wrap_liftAt z (dom y hy), wrap_liftAt z (dom x hx), p.sep_symm] at dist
  simp only [pairLog, dist]
  rfl

theorem layout_hard {η d L : ℝ} {s : Parts} {p : Period} {z : Plane}
    (h : Layout s p z η d L) (hp : 100*L ≤ p.L) (hη : 0 < η) (hd : 2*η ≤ d) :
    let H := fun X => hardLog η none (up p z X)
    hardLog η p s.whole = H s.ann + (H (s.D ∪ s.I)-H s.I) +
      (hardLog η p (s.O ∪ s.F)-H s.O) := by
  have inner := hard_local hη hd h.apart.1 h.farD
  have dis : Disjoint (s.I ∪ s.M) (s.O ∪ s.F) :=
    Finset.disjoint_union_left.mpr ⟨h.apart.2.1.mono_right Finset.subset_union_right,
      h.apart.2.2.1⟩
  have outer := hard_local hη hd dis h.farF
  rw [Finset.union_assoc s.I s.M] at outer
  have ann : s.ann ⊆ s.base := Finset.subset_union_right
  have i : s.I ⊆ s.base := Finset.subset_union_left.trans (Finset.subset_union_left.trans ann)
  have o : s.O ⊆ s.base := Finset.subset_union_right.trans ann
  have di : s.D ∪ s.I ⊆ s.base := Finset.union_subset Finset.subset_union_left i
  dsimp only
  rw [hard_up h hp ann, hard_up h hp di, hard_up h hp i, hard_up h hp o]
  unfold Parts.whole Parts.ann
  linarith only [inner, outer]

end Orient.Swap.End
