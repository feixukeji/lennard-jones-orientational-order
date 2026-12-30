import Orient.Swap.Rows

/-! The local increment before (6.1)'s independent smoothing, in a
disc of radius `r` with a margin `R`. Each deleted point can have all
its images anywhere outside this margin. -/
noncomputable section
open Set LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {η R r : ℝ} {p : Period} {A C F : Cloud} {z : Plane}

lemma interaction_far (w : Window) (hη : 0 < η) (hr : η ≤ R)
    (hs : separated p η F) (hl : η ≤ p.L)
    (far : ∀ x ∈ A, ∀ y ∈ F, R ≤ sepDist p y.1 x.1) :
    |interaction (potential w p) A F| ≤ A.card * pairTail w η R := by
  change |∑ x ∈ A, row w p x.1 F| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun x hx => row_far w hη hr hs hl _ (far x hx)).trans_eq (by simp)

lemma short_range (hr : 8*r ≤ p.L)
    (inside : ∀ x ∈ up p z (A ∪ C), x.1 ∈ Metric.closedBall z r)
    (near : ∀ x ∈ up p z A, ‖x.1-z‖ ≤ r-R) :
    ∀ x ∈ up p z A, ∀ y ∈ up p z A ∪ up p z C, ‖y.1-x.1‖ ≤ p.L-R := by
  rw [show up p z (A ∪ C) = up p z A ∪ up p z C from Finset.image_union ..] at inside
  intro x hx y hy
  have h := Metric.mem_closedBall.mp (inside y hy)
  rw [dist_eq_norm] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [norm_sub_rev z]
  linarith [near x hx,norm_nonneg (y.1-z)]

lemma energy_increment (w : Window) (hη : 0 < η) (hs : separated p η (A ∪ C))
    (hl : η ≤ p.L) (hc : ∀ u ∈ A ∪ C, u.1 ∈ p.domain) (ha : Disjoint A C) :
    p.energy w.m w.n (points (A ∪ C)) - p.energy w.m w.n (points C) =
      interaction (potential w p) A A / 2 + interaction (potential w p) A C := by
  have sep : separated p η C := fun _ h _ g => hs _ (Finset.mem_union_right _ h)
    _ (Finset.mem_union_right _ g)
  rw [period_energy w hη hs hl hc,period_energy w hη sep hl
    (fun _ h => hc _ (Finset.mem_union_right _ h)),← mul_sub]
  change 1/2*(interaction (potential w p) (A ∪ C) (A ∪ C) - interaction (potential w p) C C) = _
  rw [interaction_sub _ (potential_sym w p) ha]
  ring

lemma localized_energy (w : Window) (hr : 8*r ≤ p.L) (hη : 0 < η) (hR : η ≤ R)
    (hl : η ≤ p.L) (hs : separated p η (A ∪ (C ∪ F)))
    (hc : ∀ u ∈ A ∪ (C ∪ F), u.1 ∈ p.domain) (hd : Disjoint C F) (ha : Disjoint A (C ∪ F))
    (inside : ∀ x ∈ up p z (A ∪ C), x.1 ∈ Metric.closedBall z r)
    (near : ∀ x ∈ up p z A, ‖x.1-z‖ ≤ r-R)
    (far : ∀ x ∈ A, ∀ y ∈ F, R ≤ sepDist p y.1 x.1) :
    |(p.energy w.m w.n (points (A ∪ (C ∪ F))) - p.energy w.m w.n (points (C ∪ F))) -
      (interaction (plainPair w) (up p z (A ∪ C)) (up p z (A ∪ C)) -
        interaction (plainPair w) (up p z C) (up p z C))/2| ≤
      A.card * (5/2*pairTail w η R) := by
  have a : A ⊆ A ∪ (C ∪ F) := Finset.subset_union_left
  have c : C ⊆ A ∪ (C ∪ F) := Finset.subset_union_left.trans Finset.subset_union_right
  have f : F ⊆ A ∪ (C ∪ F) := Finset.subset_union_right.trans Finset.subset_union_right
  have v : ValidCloud p η (A ∪ (C ∪ F)) := ⟨hs,fun _ h => wrap_id (hc _ h)⟩
  have sub := short_range hr inside near
  have aa := interaction_near (A := A) (z := z) w hη hR (v.mono a).1 hl
    (fun _ h => hc _ (a h)) (fun _ h => hc _ (a h))
    (fun x hx y hy => sub x hx y (Finset.mem_union_left _ hy))
  have ac := interaction_near (A := A) (z := z) w hη hR (v.mono c).1 hl
    (fun _ h => hc _ (a h)) (fun _ h => hc _ (c h))
    (fun x hx y hy => sub x hx y (Finset.mem_union_right _ hy))
  have af := interaction_far w hη hR (v.mono f).1 hl far
  have split : interaction (potential w p) A (C ∪ F) =
      interaction (potential w p) A C + interaction (potential w p) A F := by
    simp only [interaction,Finset.sum_union hd,Finset.sum_add_distrib]
  have du := up_disjoint (z := z) (fun u h => hc u (Finset.union_subset a c h))
    (ha.mono_right (show C ⊆ C ∪ F from Finset.subset_union_left))
  rw [energy_increment w hη hs hl hc ha,split,
    show up p z (A ∪ C) = up p z A ∪ up p z C from Finset.image_union ..,
    interaction_sub _ (plain_sym w) du]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp aa,abs_le.mp ac,abs_le.mp af])

def errorPerSite (a : Params) (b R : ℝ) :=
  a.β * (5/2*pairTail a.w a.η R) + (4*b*(2 / (a.η^2*(R-a.η/2)^4)) + b/R^4)

theorem localized {a : Params} {U : Correction} {b L : ℝ}
    (sm : small a.η L b U) (hb : 0 ≤ b) (hp : L ≤ p.L)
    (hβ : 0 < a.β) (hr : 8*r ≤ p.L) (hη : 0 < a.η) (hR : a.η ≤ R)
    (hl : a.η ≤ p.L) (hs : separated p a.η (A ∪ (C ∪ F)))
    (hc : ∀ u ∈ A ∪ (C ∪ F), u.1 ∈ p.domain) (hd : Disjoint C F) (ha : Disjoint A (C ∪ F))
    (inside : ∀ x ∈ up p z (A ∪ C), x.1 ∈ Metric.closedBall z r)
    (near : ∀ x ∈ up p z A, ‖x.1-z‖ ≤ r-R)
    (far : ∀ x ∈ A, ∀ y ∈ F, R ≤ sepDist p y.1 x.1) :
    let H := fun X => -a.β * p.energy a.w.m a.w.n (points X) + U p X
    |H (A ∪ (C ∪ F)) - H (C ∪ F) -
      (planeH a U (up p z (A ∪ C)) - planeH a U (up p z C))| ≤
        A.card * errorPerSite a b R := by
  intro H
  have e := localized_energy a.w hr hη hR hl hs hc hd ha inside near far
  have u := localized_correction sm hb hp hr hη hR hs hc hd ha inside near far
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  unfold H errorPerSite
  rw [plane_eq,plane_eq]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp u,
    mul_le_mul_of_nonneg_left e₁ hβ.le,mul_le_mul_of_nonneg_left e₂ hβ.le])

end Orient.Swap
