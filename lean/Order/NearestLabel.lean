import Order.Wedge

/-! Sample a field at a nearest label of the periodic configuration.
If the label is free, its complete star bounds the sampling distance.
Thus a short mesh edge either sees two pins or stays in a single chart. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}

def Closest (p : Period) (b : Record) (y : b.Space) (x : Plane) (i : b.Label) :=
  ∀ j : b.Label, sepDist p (b.pos y i) x ≤ sepDist p (b.pos y j) x

lemma closest_at (p : Period) (b : Record) (y : b.Space) (i : b.Label) (x : Plane)
    (hx : sepDist p (b.pos y i) x = 0) : Closest p b y x i :=
  fun _ => hx.trans_le (p.sep_nonneg _ _)

def sample (p : Period) (b : Record) (y : b.Space) (i : b.Label) (x : Plane) :=
  (exists_min_image (univ : Finset b.Label) (fun j => sepDist p (b.pos y j) x)
    ⟨i,mem_univ _⟩).choose

lemma sample_closest (p : Period) (b : Record) (y : b.Space) (i : b.Label) (x : Plane) :
    Closest p b y x (sample p b y i x) :=
  fun j => (exists_min_image (univ : Finset b.Label) (fun j => sepDist p (b.pos y j) x)
    ⟨i,mem_univ _⟩).choose_spec.2 j (mem_univ _)

namespace Net
variable (G : Net b p y l a.analytic)

include G in
lemma closest_free (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    {x : Plane} {i : Fin b.free} (hi : Closest p b y x (.inr i)) :
    sepDist p (y i) x < 13/10*l := by
  by_contra! far
  rw [← G.ext.positions i] at far
  obtain ⟨k,hk⟩ := G.step_towards hl hq buf ok _ (mem_image_of_mem _ (mem_univ i)) x far
  rw [G.label_dist,G.ext.positions] at hk
  have h := hi (G.label (G.fans.back (G.ext.map i,k)).1)
  change sepDist p (y i) x ≤ _ at h
  linarith only [hl,hk,h]

end Net

def spend (p : Period) (y : b.Space) (l : ℝ) (E : Fin b.free → ℝ) (x : Plane) :=
  ∑ i, if sepDist p x (y i) < 2*l then E i else 0

lemma spend_nn {E : Fin b.free → ℝ} (he : ∀ i, 0 ≤ E i) (x : Plane) :
    0 ≤ spend p y l E x :=
  sum_nonneg fun _ _ => by split; exact he _; exact le_rfl

lemma closest_charge {E : Fin b.free → ℝ} (he : ∀ i, 0 ≤ E i)
    {X : b.Label → ℝ} (localBound : ∀ i j, sepDist p (b.pos y j) (y i) < 4*l →
      (X j-X (.inr i))^2 ≤ E i)
    (hl : 0 < l) {x z : Plane} {i : Fin b.free} {j : b.Label}
    (close : sepDist p (y i) x < 13/10*l) (hj : Closest p b y z j)
    (edge : ‖z-x‖ ≤ l/4) :
    (X j-X (.inr i))^2 ≤ spend p y l E x ∧ (X j-X (.inr i))^2 ≤ spend p y l E z := by
  have near := (p.sep_le_norm _ _).trans edge
  rw [p.sep_symm] at near
  have hop := (p.sep_triangle (y i) x z).trans (add_le_add close.le near)
  have move := hj (.inr i)
  change _ ≤ sepDist p (y i) z at move
  have short : sepDist p (b.pos y j) (y i) < 4*l := by
    apply lt_of_le_of_lt (p.sep_triangle _ z _)
    rw [p.sep_symm z]
    linarith only [hl,hop,move]
  have charge (t : Plane) (near : sepDist p (y i) t < 2*l) :
      (X j-X (.inr i))^2 ≤ spend p y l E t := by
    rw [p.sep_symm] at near
    refine (localBound i j short).trans ?_
    unfold spend
    rw [← sum_filter]
    exact single_le_sum (f := E) (fun _ _ => he _) (mem_filter.mpr ⟨mem_univ _,near⟩)
  exact ⟨charge x (by linarith only [close,hl]),charge z (by linarith only [hop,hl])⟩

namespace Net
variable (G : Net b p y l a.analytic)

include G in
lemma mesh_step (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    {E : Fin b.free → ℝ} (he : ∀ i, 0 ≤ E i) {X : b.Label → ℝ}
    (zero : ∀ i, X (.inl i) = 0)
    (localBound : ∀ i j, sepDist p (b.pos y j) (y i) < 4*l → (X j-X (.inr i))^2 ≤ E i)
    {x z : Plane} {i j : b.Label} (hi : Closest p b y x i) (hj : Closest p b y z j)
    (edge : ‖z-x‖ ≤ l/4) : (X j-X i)^2 ≤ spend p y l E x := by
  cases i with
  | inr i => exact (closest_charge he localBound hl (G.closest_free hl hq buf ok hi) hj edge).1
  | inl i =>
    cases j with
    | inl j =>
      rw [zero,zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]
      exact spend_nn he _
    | inr j =>
      rw [norm_sub_rev] at edge
      rw [← neg_sub (X (.inl i)) (X (.inr j)),neg_sq]
      exact (closest_charge he localBound hl (G.closest_free hl hq buf ok hj) hi edge).2

end Net
end Orient.Vib.Pinned
