import Orient.Vib.Gra.RootSum

/-! Evaluate the localized insertion on any chart containing the support
of its retention probabilities. Extra entries in the chart are allowed. -/
noncomputable section
open LJ Finset Orient.Concrete
open MeasureTheory hiding average
open scoped Classical
namespace Orient.Vib.Root

variable {ι : Type} {η t L : ℝ} {U : Correction}

lemma average_trim {I J : Finset ι} (h : J ⊆ I) {p : ι → ℝ}
    (zero : ∀ i ∈ I, i ∉ J → p i = 0) (f : Finset ι → ℝ) :
    average I p f = average J p f := by
  induction I using Finset.induction_on generalizing J f with
  | empty => simp [subset_empty.mp h]
  | @insert i I hi ih =>
    by_cases e : i ∈ J
    · have a : J.erase i ⊆ I := by
        intro j hj
        exact (mem_insert.mp (h (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      have b (j) (hj : j ∈ I) (v : j ∉ J.erase i) : p j = 0 :=
        zero j (mem_insert_of_mem hj) (fun hj' => v (mem_erase.mpr
          ⟨ne_of_mem_of_not_mem hj hi,hj'⟩))
      rw [average_insert hi]
      conv_rhs => rw [← insert_erase e,average_insert (notMem_erase i J)]
      rw [ih a b,ih a b]
    · rw [average_insert hi,zero i (mem_insert_self _ _) e]
      have a : J ⊆ I := by
        intro j hj
        exact (mem_insert.mp (h hj)).resolve_left (ne_of_mem_of_not_mem hj e)
      simp only [sub_zero,one_mul,zero_mul,add_zero]
      exact ih a (fun j hj => zero j (mem_insert_of_mem hj)) f

lemma average_rename {I : Finset ι} {w : ι → ℝ} {p : Lattice → ℝ}
    {f : Finset ι → ℝ} {g : Finset Lattice → ℝ} {v : ι → Lattice}
    (inj : Set.InjOn v I) (hw : ∀ i ∈ I, w i = p (v i))
    (hf : ∀ S ⊆ I, f S = g (S.image v)) :
    average I w f = average (I.image v) p g := by
  rw [average,average,powerset_image,sum_image (image_injOn_powerset_of_injOn inj)]
  apply sum_congr rfl
  intro S hs
  rw [hf S (mem_powerset.mp hs),prod_image inj]
  congr 1
  apply prod_congr rfl
  intro i hi
  have e : v i ∈ S.image v ↔ i ∈ S := by
    refine ⟨fun h => ?_,mem_image_of_mem _⟩
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    exact inj (mem_powerset.mp hs hj) hi eq ▸ hj
  simp only [hw _ hi,e]

variable {x : ι → Plane} {i : ι} {I J : Finset ι}

lemma moved_eval (h : Regular η L U) (x : ι → Plane) (S : Finset ι)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → η < ‖x i - x j‖)
    (Q : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) :
    eval none U (fun j => Q (x j-z)) S = eval none U x S := by
  have hs : separated none η (S.image fun j => (x j,(∅:Bits))) := by
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact sep _ hi _ hj (by rintro rfl; contradiction)
  have g := h.2.1 _ hs ((IsometryEquiv.addRight (-z)).trans Q.toIsometryEquiv)
  rw [image_image] at g
  simp only [eval,rep,sub_eq_add_neg]
  exact g

theorem on_chart (h : Regular η L U) (ht : 0 < t)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → η < ‖x i - x j‖) (hi : i ∈ I)
    (sub : J ⊆ I.erase i) (all : ∀ j ∈ I.erase i, ‖x j-x i‖ < t → j ∈ J)
    {v : ι → Lattice} (inj : Set.InjOn v J) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    {V : Finset Lattice} (inside : J.image v ⊆ V)
    {z : Patch} (realized : ∀ j ∈ J, z (v j) = Q (x j-x i))
    (unused : ∀ k ∈ V, k ∉ J.image v → t ≤ ‖z k‖) :
    planeRank U x I i t = insertion U V t z := by
  rw [planeRank,insertion_eq]
  congr 1
  funext u
  unfold integrand
  rw [average_trim sub (by
    intro j hj hn
    rw [weights,fall_zero (half_lt_self ht) (le_of_not_gt (fun d => hn (all j hj d))),mul_zero]),
    average_trim inside (by
      intro k hk hn; rw [fall_zero (half_lt_self ht) (unused _ hk hn),mul_zero])]
  apply average_rename inj
  · intro j hj
    rw [weights,realized j hj,LinearIsometryEquiv.norm_map]
  intro S hs
  let y := fun j => Q (x j-x i)
  have ss : S ⊆ I := (hs.trans sub).trans (erase_subset _ _)
  have e (T : Finset ι) (hh : T ⊆ I) : eval none U y T = eval none U x T :=
    moved_eval h x T (fun j hj k hk => sep j (hh hj) k (hh hk)) Q (x i)
  have eq : (S.image v).image (fun k => (z k,(∅:Bits))) =
      S.image (fun j => (y j,∅)) := by
    rw [image_image]
    exact image_congr fun j hj => Prod.ext (realized _ (hs hj)) rfl
  unfold delta
  rw [← e _ (insert_subset hi ss),← e _ ss]
  simp only [eval,rep,rootDiff,listed,image_insert,eq]
  simp [y]

end Orient.Vib.Root
