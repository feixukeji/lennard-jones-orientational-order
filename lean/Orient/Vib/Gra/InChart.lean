import Orient.Vib.Gra.Shell
import Orient.Vib.Gra.Normalize

/-! On the whole inner chart one can change the offsets and the field
while retaining the same indexing set. -/
noncomputable section
open LJ hiding phi
open LJ.Local Orient.Concrete Finset
open scoped Classical
namespace Orient.Vib
namespace DiscChart

variable {l u : ℝ} {S : Config} {z : Plane} (c : DiscChart S z l u)

def atIndex (a : Lattice) :=
  if h : a ∈ c.index '' disc S z l u then h.choose else z

lemma retrieve {x : Plane} (h : x ∈ disc S z l u) : c.atIndex (c.index x) = x := by
  have a := Set.mem_image_of_mem c.index h
  rw [atIndex,dite_eq_left a]
  exact c.inj a.choose_spec.1 h a.choose_spec.2

lemma at_root (hz : z ∈ disc S z l u) : c.atIndex 0 = z := by
  rw [← c.root]
  exact c.retrieve hz

lemma image {a : Lattice} (h : ‖triPoint 1 a‖ ≤ 9/10*u) :
    c.atIndex a ∈ disc S z l u ∧ c.index (c.atIndex a) = a := by
  rw [atIndex,dite_eq_left (c.fill a h)]
  exact (c.fill a h).choose_spec

lemma small_index (hl : 0 < l) (hu : 0 < u) {x : Plane} (hx : x ∈ S.val)
    (d : ‖x-z‖ ≤ 2/5*u*l) :
    x ∈ disc S z l u ∧ ‖pt (c.index x)‖ ≤ u/2 := by
  have m : x ∈ disc S z l u := ⟨hx,Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]; linarith [mul_pos hu hl])⟩
  refine ⟨m,?_⟩
  apply (norm_le_norm_sub_add _ (rotP c.angle (units l z x))).trans
  rw [LinearIsometryEquiv.norm_map,unit_norm hl]
  have h := (div_le_iff₀ hl).mpr d
  unfold pt
  linarith [c.close _ m]

def patch (F : Plane → Plane) (Q : Plane ≃ₗᵢ[ℝ] Plane) (a : Lattice) :=
  Q (F (c.atIndex a)-F z)

lemma patch_zero (hz : z ∈ disc S z l u) (F : Plane → Plane) (Q : Plane ≃ₗᵢ[ℝ] Plane) :
    c.patch F Q 0 = 0 := by rw [patch,c.at_root hz,sub_self,map_zero]

lemma patch_apart {η : ℝ} (F : Plane → Plane) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (r : ℝ) (hr : r ≤ 9/10*u) (hu : 0 < u)
    (sep : ∀ x ∈ disc S z l u, ∀ y ∈ disc S z l u, x ≠ y → η < ‖F x-F y‖) :
    Apart η (c.patch F Q) (insert 0 (offsets r)) := by
  have m (a) (h : a ∈ insert 0 (offsets r)) :
      c.atIndex a ∈ disc S z l u ∧ c.index (c.atIndex a) = a := by
    apply c.image
    rcases mem_insert.mp h with rfl|h
    · rw [triPoint_zero,norm_zero]; positivity
    exact ((offsets_iff _ _).mp h).2.trans hr
  intro i hi j hj ne
  rw [patch,patch,← map_sub,sub_sub_sub_cancel_right,LinearIsometryEquiv.norm_map]
  exact sep _ (m i hi).1 _ (m j hj).1 (fun h => ne
    ((m i hi).2.symm.trans ((congrArg _ h).trans (m j hj).2)))

variable {ι : Type} {x : ι → Plane} {i : ι} {I : Finset ι}
  {η L : ℝ} {U : Correction}

theorem rank (h : Regular η L U) (hl : 0 < l) (hu : 0 < u) {t : ℝ}
    (ht : 0 < t) (span : 2*t ≤ 2/5*u*l)
    (hx : ∀ j ∈ I, x j ∈ S.val) (hi : i ∈ I) (root : x i = z)
    (hit : ∀ a ∈ S.val, ‖a-z‖ < 2*t → ∃ j ∈ I, x j = a)
    (F : Plane → Plane) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (lower : ∀ a ∈ S.val, ‖a-z‖ ≤ 2*‖F a-F z‖)
    (sep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → η < ‖F (x j)-F (x k)‖)
    (he : 0 ≤ η) :
    Root.planeRank U (F ∘ x) I i t = insertion U (offsets (u/2)) t (c.patch F Q) := by
  let J := (I.erase i).filter fun j => ‖F (x j)-F z‖ < t
  let v := fun j => c.index (x j)
  have e (j) (hj : j ∈ J) :
      x j ∈ disc S z l u ∧ ‖pt (v j)‖ ≤ u/2 := by
    have a := hx j (mem_of_mem_erase (mem_filter.mp hj).1)
    exact c.small_index hl hu a (by linarith [lower _ a,(mem_filter.mp hj).2])
  have inj : Set.InjOn x I := by
    intro j hj k hk eq
    by_contra ne
    have g := sep j hj k hk ne
    rw [eq,sub_self,norm_zero] at g
    linarith
  have sub : J ⊆ I := (filter_subset _ _).trans (erase_subset _ _)
  have hz : z ∈ disc S z l u := ⟨root ▸ hx _ hi,Metric.mem_closedBall_self (by positivity)⟩
  refine Root.on_chart h ht sep hi (filter_subset _ _)
    (fun _ hj d => mem_filter.mpr ⟨hj,by simpa only [Function.comp_apply,root] using d⟩)
    (v := v) (fun j hj k hk eq =>
      inj (sub hj) (sub hk) (c.inj (e j hj).1 (e k hk).1 eq)) Q ?_ ?_ ?_
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    refine (offsets_iff _ _).mpr ⟨?_,(e _ hj).2⟩
    intro eq
    have a := c.inj (e _ hj).1 hz (eq.trans c.root.symm)
    exact (mem_erase.mp (mem_filter.mp hj).1).1 (inj (sub hj) hi (a.trans root.symm))
  · intro j hj
    rw [patch,show v j = c.index (x j) by rfl,c.retrieve (e _ hj).1]
    simp only [root]
  intro a ha missing
  obtain ⟨ne,len⟩ := (offsets_iff _ _).mp ha
  have b := c.image (a := a) (len.trans (by linarith))
  rw [patch,LinearIsometryEquiv.norm_map]
  by_contra! bad
  obtain ⟨j,hj,eq⟩ := hit _ b.1.1 (by linarith [lower _ b.1.1])
  apply missing
  refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨?_,hj⟩,by rwa [eq]⟩,?_⟩
  · rintro rfl
    exact ne (b.2.symm.trans ((congrArg c.index (eq.symm.trans root)).trans c.root))
  exact (congrArg c.index eq).trans b.2

end DiscChart
end Orient.Vib
