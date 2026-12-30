import Order.VolumeRatesWeights

/-! A nontrivial hard-core factor only reads a pair up to distance 2η.
Longer pairs need not have the same shortest image in the two periods. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Rates
open Concrete Swap.End

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z : Plane}
  {X C A : Cloud} {x y : Plane × Bits} {e : Plane ≃ᵢ Plane}

private lemma hard_step (d : FlowLocal.Data a U j p)
    (hp : Placed p z X) (hx : x ∈ X) (hy : y ∈ X) :
    step01 ((sepDist p (p.wrap x.1) (p.wrap y.1)-a.η)/a.η) =
      step01 ((‖x.1-y.1‖-a.η)/a.η) := by
  rw [p.sep_wrap]
  have lower : min ‖x.1-y.1‖ (2*a.η) ≤ sepDist p x.1 y.1 := by
    apply le_ciInf
    intro i
    by_cases hi : i = 0
    · rw [hi,p.shift_zero,add_zero]
      exact min_le_left _ _
    refine (min_le_right _ _).trans ?_
    have pair := norm_sub_le (x.1-z) (y.1-z)
    rw [sub_sub_sub_cancel_right] at pair
    have tri := norm_sub_le (x.1-y.1+p.shift i) (x.1-y.1)
    rw [add_sub_cancel_left] at tri
    have kr := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (a.R j)) (Swap.K_large a)
    linarith only [pair,tri,p.shift_lower hi,hp.2 _ hx,hp.2 _ hy,d.scale.2.1,d.one j,kr,d.long]
  rcases le_total ‖x.1-y.1‖ (2*a.η) with near|far
  · rw [min_eq_left near] at lower
    rw [le_antisymm (p.sep_le_norm ..) lower]
  rw [min_eq_right far] at lower
  exact (Swap.step_one ((one_le_div d.valid.2.2.1).mpr (by linarith only [lower]))).trans
    (Swap.step_one ((one_le_div d.valid.2.2.1).mpr (by linarith only [far]))).symm

private lemma pair_factor (d : Data a U j p q)
    (hp : Placed p z X) (hq : Placed q (e z) (act e X)) (hx : x ∈ X) (hy : y ∈ X) :
    step01 ((sepDist p (Swap.End.rep p x).1 (Swap.End.rep p y).1-a.η)/a.η) =
      step01 ((sepDist q (Swap.End.rep q (imagePoint e x)).1
        (Swap.End.rep q (imagePoint e y)).1-a.η)/a.η) := by
  refine (hard_step d.left hp hx hy).trans (Eq.trans ?_
    (hard_step d.right hq (act_mem e hx) (act_mem e hy)).symm)
  simp only [imagePoint,Selection.norm_image]

private lemma erase_rep (h : Placed p z A) (hx : x ∈ A) :
    ((A.image (Swap.End.rep p)).erase (Swap.End.rep p x)) =
      (A.erase x).image (Swap.End.rep p) := by
  rw [← Finset.sdiff_singleton_eq_erase,← Finset.sdiff_singleton_eq_erase,
    Finset.image_sdiff_of_injOn h.injective (Finset.singleton_subset_iff.mpr hx),
    Finset.image_singleton]

lemma hard_match (d : Data a U j p q) (hp : Placed p z A) (hq : Placed q (e z) (act e A)) :
    hardFactor a.η p (down p A) = hardFactor a.η q (down q (act e A)) := by
  rw [hardFactor,hardFactor,down_rep,down_rep,Finset.prod_image hp.injective,
    Finset.prod_image hq.injective]
  apply congrArg Real.sqrt
  conv_rhs => rw [show act e A = A.image (imagePoint e) from rfl,
    Finset.prod_image (imagePoint_injective e).injOn]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [show A.image (imagePoint e) = act e A from rfl,erase_rep hp hx,erase_rep hq (act_mem e hx),
    Finset.prod_image (hp.sub (Finset.erase_subset x A)).injective,
    Finset.prod_image (hq.sub (Finset.erase_subset (imagePoint e x) (act e A))).injective]
  rw [show act e A = A.image (imagePoint e) from rfl,← Finset.image_erase (imagePoint_injective e),
    Finset.prod_image (imagePoint_injective e).injOn]
  exact Finset.prod_congr rfl fun _ hy => pair_factor d hp hq hx (Finset.mem_of_mem_erase hy)

lemma cross_match (d : Data a U j p q) (hp : Placed p z (C ∪ A))
    (hq : Placed q (e z) (act e (C ∪ A))) :
    let r := run a U
    r.crossFactor p (down p C) (down p A) =
      r.crossFactor q (down q (act e C)) (down q (act e A)) := by
  intro r
  have pa := hp.sub (C := A) Finset.subset_union_right
  have pc := hp.sub (C := C) Finset.subset_union_left
  have qa := hq.sub (act_sub e (show A ⊆ C ∪ A from Finset.subset_union_right))
  have qc := hq.sub (act_sub e (show C ⊆ C ∪ A from Finset.subset_union_left))
  rw [Run.crossFactor,Run.crossFactor]
  refine congrArg₂ (fun x y : ℝ => x*y) (hard_match d pa qa) ?_
  simp only [down_rep,Finset.prod_image pa.injective,Finset.prod_image pc.injective,
    Finset.prod_image qa.injective,Finset.prod_image qc.injective]
  simp only [show act e A = A.image (imagePoint e) from rfl,
    show act e C = C.image (imagePoint e) from rfl,Finset.prod_image (imagePoint_injective e).injOn]
  exact Finset.prod_congr rfl fun _ hx => Finset.prod_congr rfl fun _ hy =>
    pair_factor d hp hq (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hy)

end Orient.Evo.Volume.Rates
