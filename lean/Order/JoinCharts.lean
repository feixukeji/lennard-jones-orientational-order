import Orient.Rec.Fibre.Small

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def InteriorSite (S D : Set Plane) (l : ℝ) (x : Plane) :=
  x ∈ D ∧ ∀ y ∈ S, near l x y → y ∈ D

def LinkedSites (S D : Set Plane) (l : ℝ) (x y : Plane) :=
  InteriorSite S D l x ∧ InteriorSite S D l y ∧ near l x y

private lemma star_transition {S D : Set Plane} {l q : ℝ} {f g : Plane → Lattice}
    (a : Slice S D l q f) (b : Slice S D l q g) {x : Plane} (mx : InteriorSite S D l x) :
    ∃ k : Fin 6, ∀ y ∈ D, near l x y → g y - g x = turn k false (f y - f x) := by
  obtain ⟨F, cF, mF, eF⟩ := a.indices mx.1 mx.2
  obtain ⟨G, cG, _, eG⟩ := b.indices mx.1 mx.2
  have sub (i : Fin 6) : ∃ j, G j = F i := by
    apply cG.1 _ (a.good _ (mF i)).1
    apply (a.edges _ mx.1 _ (mF i)).mpr
    rw [eF, add_sub_cancel_left]
    exact Rigid.hex_one.mpr ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := sub 0
  have hq : 0 ≤ q := (abs_nonneg _).trans (cF.2 0).1
  have hs : q ≤ 1/500 := by linarith [a.small]
  have u := (spokes_of_err a.pos hq hs cF.2).weaken a.pos
  have t : Spokes l x (fun i => G (k+i)) 0.01 :=
    (spokes_of_err (f := fun i => G (k+i)) a.pos hq hs (fun i => by
      rw [← add_assoc]; exact cG.2 _)).weaken a.pos
  have eq : ∀ i, F i = G (k+i) := by
    refine u.agree t a.pos (fun i => ?_) 0 (by simpa using hk.symm)
    obtain ⟨j, hj⟩ := sub i
    exact ⟨j-k, by simpa using hj⟩
  refine ⟨k, fun y my hy => ?_⟩
  obtain ⟨i, rfl⟩ := cF.1 y (a.good _ my).1 hy
  rw [eF, add_sub_cancel_left, turn_eu, eq i, eG, add_sub_cancel_left]

theorem chart_transition {S D : Set Plane} {l q : ℝ} {f g : Plane → Lattice}
    (a : Slice S D l q f) (b : Slice S D l q g) {x : Plane} (mx : InteriorSite S D l x) :
    ∃ k : Fin 6, ∃ w : Lattice, ∀ y, Relation.ReflTransGen (LinkedSites S D l) x y →
      g y = w + turn k false (f y) := by
  obtain ⟨k, hk⟩ := star_transition a b mx
  let w := g x - turn k false (f x)
  refine ⟨k, w, ?_⟩
  suffices ∀ y, Relation.ReflTransGen (LinkedSites S D l) x y →
      g y = w + turn k false (f y) ∧
      ∀ z ∈ D, near l y z → g z - g y = turn k false (f z - f y) from
    fun y path => (this y path).1
  intro y path
  induction path with
  | refl => exact ⟨(sub_add_cancel _ _).symm, hk⟩
  | @tail y z _ edge ih =>
    obtain ⟨my, mz, hyz⟩ := edge
    have gz : g z = w + turn k false (f z) := by
      rw [sub_eq_iff_eq_add.mp (ih.2 z mz.1 hyz), ih.1, add_left_comm, ← turn_add,
        sub_add_cancel]
    obtain ⟨j, hj⟩ := star_transition a b mz
    -- The reverse edge fixes the rotation at the new centre.
    have hzy : near l z y := ⟨hyz.1.symm, by rw [norm_sub_rev]; exact hyz.2⟩
    have back : g y - g z = turn k false (f y - f z) := by
      rw [ih.1, gz, add_sub_add_left_eq_sub, sub_eq_iff_eq_add, ← turn_add, sub_add_cancel]
    have same := (hj y my.1 hzy).symm.trans back
    obtain ⟨i, hi⟩ := Rigid.hex_one.mp ((a.edges z mz.1 y my.1).mp hzy)
    rw [hi, turn_eu, turn_eu] at same
    have ej : j = k := add_right_cancel (eu_inj same)
    exact ⟨gz, ej ▸ hj⟩

end Orient.Rec.Fibre
