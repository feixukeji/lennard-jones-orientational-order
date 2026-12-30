import Order.LocalHJetsProduct
import Orient.Evo.Dyn.Convolution
import Orient.Swap.Loc.Bounds

/-! A fixed measurable bounded extension of the two plane energies.
The extension agrees with the original correction on every configuration
sampled by the mollifier. -/
noncomputable section
open LJ Set Filter MeasureTheory Topology
open scoped Classical ENNReal
namespace Orient.Swap.Jet.LocalBound
open Concrete

abbrev Particle := Plane × Bits

def pointsAt (I B : Cloud) (y : I → Plane) : Cloud :=
  (Finset.univ.filter fun i : I => i.val ∈ B).image fun i => (y i,i.val.2)

def truncate (a : Params) (V : Correction) (R : ℕ) (B : Cloud) : ℝ :=
  let K := 2*(R:ℝ)^8
  max (-K) (min K (planeH a (Evo.Dyn.clipped a V) B))

def difference (a : Params) (V : Correction) (R : ℕ) (I B : Cloud) (y : I → Plane) : ℝ :=
  truncate a V R (pointsAt I I y) - truncate a V R (pointsAt I B y)

variable {a : Params} {U : Correction} {j : ℕ} {I B : Cloud}

private lemma points_many (I B : Cloud) : Evo.Dyn.Many (pointsAt I B) := by
  let S := Finset.univ.filter fun i : I => i.val ∈ B
  refine (Evo.Dyn.Many.const S).map (p := fun (y : I → Plane) i => (y i,i.val.2)) ?_
  intro δ _ f mf i mi
  exact Evo.Dyn.cases_countable (f := fun t k => (f t k,k.val.2)) mi fun k =>
    ((measurable_pi_apply k).comp mf).prodMk measurable_const

lemma difference_bound (a : Params) (V : Correction) (R : ℕ) (I B : Cloud) (y : I → Plane) :
    |difference a V R I B y| ≤ 4*(R:ℝ)^8 := by
  have le (C : Cloud) : |truncate a V R C| ≤ 2*(R:ℝ)^8 := by
    unfold truncate
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩
  exact (abs_sub _ _).trans ((add_le_add (le _) (le _)).trans_eq (by ring))

lemma difference_local {V : Correction} {L : ℝ} (h : Regular a.η L V) (R : ℕ) (I B : Cloud) :
    LocallyIntegrable (difference a V R I B) volume := by
  have m (T : Cloud) : Measurable fun y => truncate a V R (pointsAt I T y) :=
    measurable_const.max (measurable_const.min (Evo.Dyn.safe_plane a h (points_many I T)))
  have md : Measurable (difference a V R I B) := (m I).sub (m B)
  exact (memLp_top_of_bound md.aestronglyMeasurable (4*(R:ℝ)^8)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact difference_bound ..)).locallyIntegrable
    le_top

lemma truncate_eq (s : RefillScale a) (n : Numeric a) (v : a.Valid) (hi : (run a U).Input j)
    (sep : separated none a.η B) (card : B.card ≤ (a.R j)^3) :
    truncate a ((run a U).U j) (a.R j) B = planeH a ((run a U).U j) B := by
  have h := abs_le.mp (s.plane n v hi B sep card)
  have e : planeH a (Evo.Dyn.clipped a ((run a U).U j)) B = planeH a ((run a U).U j) B := by
    rw [planeH,planeH,Evo.Dyn.clipped,Evo.Dyn.safe,ite_eq_left ⟨sep,by simp [Evo.Dyn.inCell]⟩]
  unfold truncate
  dsimp only
  rw [e,min_eq_right h.2,max_eq_right h.1]

def centreAt (R : ℕ) (z : Plane) (I : Cloud) (y : Particle → Particle) (i : I) :=
  z + (1+(1:ℝ)/(R:ℝ)^6) • ((y i).1-z)

private lemma reindex (R : ℕ) (z : Plane) (y : Particle → Particle)
    (inj : InjOn y ↑I) (marks : ∀ b, (y b).2 = b.2)
    (e : I ≃ ↥(I.image y)) (he : ∀ i, (e i).val = y i)
    (u : I → Plane) (w : ↥(I.image y) → Plane) (ew : ∀ i, w (e i) = u i) (sub : B ⊆ I) :
    dilate z (1/(R:ℝ)^6) (I.image y) w (B.image y) =
      pointsAt I B (centreAt R z I y + u) := by
  have pt (i : I) :
      (z + (1+1/(R:ℝ)^6) • ((e i).val.1-z) + w (e i),(e i).val.2) =
        ((centreAt R z I y + u) i,i.val.2) := by
    rw [he,marks,ew]
    rfl
  ext b
  simp only [dilate,pointsAt,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,⟨i,hi,h⟩,rfl⟩
    obtain ⟨t,rfl⟩ := e.surjective k
    have same : i = t.val := inj (sub hi) t.property (h.trans (he t))
    exact ⟨t,same ▸ hi,(pt t).symm⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨e i,⟨i,hi,(he i).symm⟩,pt i⟩

lemma conv_formula (s : RefillScale a) (n : Numeric a) (v : a.Valid) (hi : (run a U).Input j)
    (z : Plane) (B A : Cloud) (y : Particle → Particle)
    (inj : InjOn y ↑(B ∪ A)) (marks : ∀ b, (y b).2 = b.2)
    (sep : separated none a.η ((B ∪ A).image y)) (card : (B ∪ A).card ≤ (a.R j)^3) :
    let R := a.R j
    let V := (run a U).U j
    let I := B ∪ A
    let r := a.η/(8*(R:ℝ)^6)
    convolve a V R z (B.image y) (A.image y) =
      ∫ u : I → Plane, (∏ i, kernel r (u i) / (∫ w, kernel r w)) *
        difference a V R I B (centreAt R z I y + u) := by
  intro R V I r
  let J := I.image y
  let e : I ≃ J := Equiv.ofBijective
    (fun i => ⟨y i,Finset.mem_image_of_mem _ i.property⟩)
    ⟨fun i k h => Subtype.ext (inj i.property k.property (congrArg Subtype.val h)),by
      rintro ⟨b,hb⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      exact ⟨⟨i,hi⟩,rfl⟩⟩
  let E := MeasurableEquiv.piCongrLeft (fun _ : J => Plane) e
  let t := 1/(R:ℝ)^6
  let F := fun w : J → Plane =>
    (∏ i, kernel r (w i) / (∫ x, kernel r x)) *
      (planeH a V (dilate z t J w J) - planeH a V (dilate z t J w (B.image y)))
  have lhs : convolve a V R z (B.image y) (A.image y) = ∫ w, F w := by
    unfold convolve
    rw [← Finset.image_union]
    rfl
  refine lhs.trans (((volume_measurePreserving_piCongrLeft (fun _ : J => Plane) e).integral_comp
    E.measurableEmbedding F).symm.trans (integral_congr_ae (.of_forall fun u => ?_)))
  have ew (i) : E u (e i) = u i := Equiv.piCongrLeft_apply_apply (P := fun _ : J => Plane) e u i
  have b : (∏ i, kernel r (E u i) / (∫ x, kernel r x)) =
      ∏ i, kernel r (u i) / (∫ x, kernel r x) := by
    rw [← Equiv.prod_comp e]
    simp only [ew]
  change F (E u) = _
  dsimp only [F]
  rw [b]
  by_cases zero : (∏ i, kernel r (u i) / (∫ x, kernel r x)) = 0
  · rw [zero,zero_mul,zero_mul]
  have rp : 0 < (R:ℝ) := zero_lt_one.trans_le (s.one n j)
  have η := v.2.2.1
  have small (i) : ‖E u i‖ ≤ a.η*t/8 := by
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [ew]
    refine le_trans (b := r) (le_of_not_gt fun bad => zero ?_) (le_of_eq (by unfold r t; ring))
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [kernel_off (by unfold r; positivity) bad,zero_div])
  have eq (T : Cloud) (sub : T ⊆ I) :
      planeH a V (dilate z t J (E u) (T.image y)) =
        truncate a V R (pointsAt I T (centreAt R z I y + u)) := by
    rw [← reindex R z y inj marks e (fun _ => rfl) u (E u) ew sub]
    exact (truncate_eq s n v hi (dilate_sep (by unfold t; positivity) η z sep small _)
      ((dilate_card ..).trans (Finset.card_image_le.trans card))).symm
  exact congrArg (_ * ·) (congrArg₂ (· - ·) (eq I (Finset.Subset.refl _))
    (eq B Finset.subset_union_left))

end Orient.Swap.Jet.LocalBound
