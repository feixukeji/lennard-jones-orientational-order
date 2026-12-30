import Orient.Swap.LocalEnergy

/-! The smooth three-term expansion in §6. Use `localized` first for the
core, then for all annular sites below the outer end. The exterior is never
enumerated in the error bound. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {p : Period} {b L d r : ℝ} {z : Plane}
  {D I M O F : Cloud}

theorem split_energy (sm : small a.η L b U) (hb : 0 ≤ b) (hp : L ≤ p.L)
    (hβ : 0 < a.β) (hr : 8*r ≤ p.L) (hη : 0 < a.η) (hd : a.η ≤ d) (hl : a.η ≤ p.L)
    (hs : separated p a.η (D ∪ (I ∪ (M ∪ (O ∪ F)))))
    (hc : ∀ u ∈ D ∪ (I ∪ (M ∪ (O ∪ F))), u.1 ∈ p.domain)
    (dd : Disjoint D (I ∪ (M ∪ (O ∪ F)))) (di : Disjoint I (M ∪ (O ∪ F)))
    (dm : Disjoint M (O ∪ F)) (do' : Disjoint O F)
    (inside : ∀ x ∈ up p z (D ∪ ((I ∪ M) ∪ O)), x.1 ∈ Metric.closedBall z r)
    (near : ∀ x ∈ up p z (D ∪ (I ∪ M)), ‖x.1-z‖ ≤ r-d)
    (farD : ∀ x ∈ D, ∀ y ∈ M ∪ (O ∪ F), d ≤ sepDist p y.1 x.1)
    (farF : ∀ x ∈ I ∪ M, ∀ y ∈ F, d ≤ sepDist p y.1 x.1) :
    let H := fun X => -a.β * p.energy a.w.m a.w.n (points X) + U p X
    let P := fun X => planeH a U (up p z X)
    |H (D ∪ (I ∪ (M ∪ (O ∪ F)))) -
      ((P ((I ∪ M) ∪ O)) + (P (D ∪ I) - P I) + (H (O ∪ F) - P O))| ≤
        (D.card + (I ∪ M).card:ℝ) * errorPerSite a b d := by
  intro H P
  have mono {X Y : Cloud} (sub : X ⊆ Y) : up p z X ⊆ up p z Y := Finset.image_mono _ sub
  have sub : I ⊆ I ∪ M := Finset.subset_union_left
  have core := localized sm hb hp hβ hr hη hd hl hs hc di dd
    (z := z) (fun _ hx => inside _ (mono (Finset.union_subset_union (Finset.Subset.refl _)
      (sub.trans Finset.subset_union_left)) hx))
    (fun _ hx => near _ (mono Finset.subset_union_left hx)) farD
  have part : (I ∪ M) ∪ (O ∪ F) ⊆ D ∪ (I ∪ (M ∪ (O ∪ F))) := by
    rw [Finset.union_assoc]
    exact Finset.subset_union_right
  have sep : separated p a.η ((I ∪ M) ∪ (O ∪ F)) :=
    fun _ hx _ hy => hs _ (part hx) _ (part hy)
  have dis : Disjoint (I ∪ M) (O ∪ F) :=
    Finset.disjoint_union_left.mpr ⟨di.mono_right Finset.subset_union_right,dm⟩
  have ann := localized sm hb hp hβ hr hη hd hl sep (fun _ hx => hc _ (part hx)) do' dis
    (z := z) (fun _ hx => inside _ (mono Finset.subset_union_right hx))
    (fun _ hx => near _ (mono Finset.subset_union_right hx)) farF
  dsimp only at core ann
  rw [Finset.union_assoc I M (O ∪ F)] at ann
  rw [add_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add core ann))
  unfold H P
  congr 1
  abel

end Orient.Swap
