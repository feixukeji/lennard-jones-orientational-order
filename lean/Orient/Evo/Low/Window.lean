import Orient.Evo.Low.Truncate

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Low
open Concrete

def active (Z : Patch) (R T : ℝ) :=
  (offsets (R*T)).filter fun v => radiusWeight Z T v ≠ 0

structure WindowAt {ι : Type} (p : Period) (η : ℝ) (y : ι → Plane) (i : ι)
    (R T : ℝ) (Z : Patch) (e : Lattice → ι) (Q : Plane ≃ᵢ Plane) : Prop where
  pos : 0 < T
  fit : 8*T ≤ p.L
  zero : Z 0 = 0
  root : e 0 = i
  sep : ∀ v w, v ≠ w → η < ‖Z v-Z w‖
  torus : ∀ j k, j ≠ k → η < sepDist p (y j) (y k)
  wrap : ∀ v, p.wrap (Q (Z v)) = p.wrap (y (e v))
  inj : InjOn e ↑(insert 0 (offsets (R*T)))
  full : ∀ j, j ≠ i → sepDist p (y j) (y i) < T/2 →
    ∃ v ∈ offsets (R*T), e v = j ∧ ‖Z v‖ ≤ T/2

variable {ι : Type} {p : Period} {η L b : ℝ} {y : ι → Plane} {i : ι}
  {R T : ℝ} {Z : Patch} {e : Lattice → ι} {Q : Plane ≃ᵢ Plane} {U : Correction}

namespace WindowAt
variable (h : WindowAt p η y i R T Z e Q)
include h

lemma local_incr (sm : small η L b U) (hp : L ≤ p.L)
    {A : Finset Lattice} (sub : A ⊆ active Z R T) :
    |increment p U y i (A.image e) - increment none U Z 0 A| ≤ b / (1+T)^4 := by
  let X := Q ∘ Z
  have d (v w : Lattice) : ‖X v-X w‖ = ‖Z v-Z w‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact Q.isometry.dist_eq _ _
  have eq (B : Finset Lattice) : sampleAt p X B = sampleAt p y (B.image e) := by
    rw [sampleAt,sampleAt,Finset.image_image]
    exact Finset.image_congr fun v _ => Prod.ext (h.wrap v) rfl
  have pl (B : Finset Lattice) : U none (sampleAt none X B) = U none (sampleAt none Z B) := by
    have s : separated none η (sampleAt none Z B) := by
      intro u hu v hv ne
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact h.sep j k fun t => ne (by rw [t])
    refine Eq.trans ?_ (sm.1.2.1 _ s Q)
    rw [sampleAt,sampleAt,Finset.image_image]
    rfl
  have z : (0:Lattice) ∉ A :=
    fun m => (mem_offsets.mp (Finset.mem_filter.mp (sub m)).1).1 rfl
  have rad (v) (hv : v ∈ insert 0 A) : ‖X v-X 0‖ ≤ T := by
    rw [d,h.zero,sub_zero]
    rcases Finset.mem_insert.mp hv with rfl|m
    · rw [h.zero,norm_zero]; exact h.pos.le
    exact (radius_small h.pos (Finset.mem_filter.mp (sub m)).2).le
  have q := volume_compare hp sm.2.1 X A 0 z h.fit rad
    (fun v _ w _ ne => by rw [d]; exact h.sep v w ne)
  simp only [increment,eq,pl,Finset.image_insert,h.root] at q
  exact q

lemma local_rank (sm : small η L b U) (hp : L ≤ p.L) :
    |rank (active Z R T) (radiusWeight Z T) (fun A => increment p U y i (A.image e)) -
      insertion U (offsets (R*T)) T Z| ≤ b / (1+T)^4 := by
  rw [insertion_rank Z h.zero,rank_trim (J := active Z R T) (Finset.filter_subset _ _)
    _ _ (fun j hj n => Classical.byContradiction fun z => n (Finset.mem_filter.mpr ⟨hj,z⟩))]
  exact rank_dist fun t ht => avg_dist (fun j _ => prod_unit ht (radius_mem _ _ _))
    fun _ m => h.local_incr sm hp m

lemma make_weights [Fintype ι] :
    ∃ w : ι → ℝ, (∀ j, w j ∈ Icc (0:ℝ) 1) ∧
    (∀ j, j ≠ i → sepDist p (y j) (y i) < T/2 → w j = 1) ∧
    ∀ f : Finset ι → ℝ, rank (Finset.univ.erase i) w f =
      rank (active Z R T) (radiusWeight Z T) (fun A => f (A.image e)) := by
  let I := active Z R T
  let J := I.image e
  let w := fun j => if m : ∃ v ∈ I, e v = j then radiusWeight Z T m.choose else 0
  have inj : InjOn e ↑I := h.inj.mono fun _ m =>
    Finset.mem_insert_of_mem (Finset.mem_filter.mp m).1
  have sub : J ⊆ Finset.univ.erase i := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    have m := (Finset.mem_filter.mp hv).1
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    exact fun a => (mem_offsets.mp m).1
      (h.inj (Finset.mem_insert_of_mem m) (Finset.mem_insert_self _ _) (a.trans h.root.symm))
  have eq (j) (hj : j ∈ I) : w (e j) = radiusWeight Z T j := by
    have a : ∃ v ∈ I, e v = e j := ⟨j,hj,rfl⟩
    rw [show w (e j) = radiusWeight Z T a.choose from dite_eq_left a,
      inj a.choose_spec.1 hj a.choose_spec.2]
  refine ⟨w,fun j => ?_,fun j n m => ?_,fun f => ?_⟩
  · unfold w
    split
    · exact radius_mem _ _ _
    exact ⟨le_rfl,zero_le_one⟩
  · obtain ⟨v,hv,rfl,d⟩ := h.full _ n m
    have one : radiusWeight Z T v = 1 := flat (by linarith [h.pos]) d
    exact (eq v (Finset.mem_filter.mpr ⟨hv,by simp [one]⟩)).trans one
  rw [rank_trim sub w f (fun j _ n => dite_eq_right (fun a => n (Finset.mem_image.mpr a)))]
  unfold rank J
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [avg_image e inj]
  exact avg_match I (fun v hv => by simp [eq v hv]) _

lemma approximate [Fintype ι] (sm : small η L b U) (hb : b ≤ 1) (hp : L ≤ p.L) :
    |rank (Finset.univ.erase i) (fun _ => 1) (increment p U y i) -
      insertion U (offsets (R*T)) T Z| ≤
      (Fintype.card ι:ℝ) * ((T/2)^6)⁻¹ + b/(1+T)^4 := by
  obtain ⟨w,a,q,d⟩ := h.make_weights
  refine (abs_sub_le _ (rank (Finset.univ.erase i) w (increment p U y i)) _).trans
    (add_le_add ?_ (by rw [d]; exact h.local_rank sm hp))
  have u := sm.2.2 2 (by decide) (by decide)
  refine (truncate u p (by rintro _ e; cases e; exact hp) y i (Finset.notMem_erase _ _)
    (fun j _ k _ => h.torus j k) (fun _ _ => ⟨zero_le_one,le_rfl⟩) (fun j _ => a j)
    (half_pos h.pos) (fun j hj t => (q j (Finset.mem_erase.mp hj).1 t).symm) hb).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)

end WindowAt
end Orient.Evo.Low
