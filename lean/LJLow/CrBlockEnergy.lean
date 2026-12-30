import LJLow.CrBlockMean

/-! # Equivalence of the labelled and finite-set square energies -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair Classical
variable {m n ℓ β M ρ : ℝ} {N : ℕ} {S : Finset Site} {Q : Finset Plane} {q : Plane}

noncomputable def points (x : Mob N) (q : Plane) (M : ℝ) :=
  (Finset.univ.filter fun i => x i ∈ Sq q M).image x

lemma mem_points {x : Mob N} {z : Plane} :
    z ∈ points x q M ↔ z ∈ range x ∧ z ∈ Sq q M := by
  simp only [points,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,rfl⟩,hi⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,hi,rfl⟩

lemma points_eq (hl : 0 < ℓ) (hQ : Boxes ℓ β S Q) (hq : q ∈ Q) (x : Mob N) :
    (points x q (side ℓ β) : Set Plane) = frY ℓ S x ∩ Sq q (side ℓ β) := by
  ext z
  rw [Finset.mem_coe,mem_points]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨⟨.inl i,rfl⟩,h⟩
  · rintro ⟨⟨i|p,rfl⟩,h⟩
    · exact ⟨⟨i,rfl⟩,h⟩
    · have hh := hQ.away q hq (triPoint ℓ p.1) h p.1 p.2
      rw [sub_self,norm_zero] at hh
      linarith

lemma blockSignal_eq (G : Ker) (q : Plane) (M : ℝ) {x : Mob N} (hi : Function.Injective x) (z : Plane) :
    blockSignal G q M x z = ∑ y ∈ points x q M, G.F (z-y) := by
  unfold points blockSignal
  rw [Finset.sum_image hi.injOn,Finset.sum_filter]

lemma blockPairs_eq (P : SPair m n ℓ) (q : Plane) (M : ℝ) {x : Mob N} (hi : Function.Injective x) :
    blockPairs P q M x = ∑ p ∈ (points x q M).offDiag, P.w (p.1 - p.2) := by
  unfold blockPairs
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => (x p.1,x p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_offDiag.mpr ⟨mem_points.mpr ⟨⟨_,rfl⟩,h2⟩,mem_points.mpr ⟨⟨_,rfl⟩,h3⟩,
      hi.ne (Finset.mem_offDiag.mp h1).2.2⟩
  · intro a _ b _ h
    exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))
  · rintro ⟨z,w⟩ h
    obtain ⟨hz,hw,hne⟩ := Finset.mem_offDiag.mp h
    obtain ⟨⟨i,hi'⟩,h1⟩ := mem_points.mp hz
    obtain ⟨⟨j,hj'⟩,h2⟩ := mem_points.mp hw
    change x i = z at hi'
    change x j = w at hj'
    subst z w
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,
      fun he => hne (congrArg x he)⟩,h1,h2⟩,rfl⟩

theorem blockEnergy_eq (P : SPair m n ℓ) (G : Ker) (q : Plane) (M ρ : ℝ)
    {x : Mob N} (hi : Function.Injective x) :
    blockEnergy P G q M ρ x = P.En G q M ρ (points x q M) := by
  unfold blockEnergy En
  simp_rw [blockPairs_eq P q M hi,blockSignal_eq G q M hi]

end LJ.Low.Index
