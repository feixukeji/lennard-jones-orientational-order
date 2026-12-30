import LJLow.CrScale

/-! # Measurability of the energy outside the selected good squares -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair Classical
variable {m n ℓ β : ℝ} {N : ℕ} {S : Finset Site}

def outside (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (β : ℝ) (x : Mob N) :=
  (interiors (good P G Q (side ℓ β) (layer β) (budget ℓ β (side ℓ β)) x)
    (side ℓ β) (19 * layer β))ᶜ

lemma meas_outside {α : Type*} [MeasurableSpace α] {f : α → Mob N} {g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (β : ℝ) :
    MeasurableSet {a | g a ∈ outside P G Q β (f a)} := by
  let M := side ℓ β
  let ρ := layer β
  have he : {a | g a ∈ outside P G Q β (f a)} =
      (⋃ q ∈ Q, {a | blockEnergy P G q M ρ (f a) ≤ 2 * budget ℓ β M} ∩
        g ⁻¹' Sqi q M (19*ρ))ᶜ := by
    ext a
    simp [outside,interiors,good,M,ρ]
  rw [he]
  exact (Q.finite_toSet.measurableSet_biUnion fun q _ => (measurableSet_le
    ((block_meas P G q M ρ).comp hf) measurable_const).inter
      (hg (isClosed_Sqi _ _ _).measurableSet)).compl

abbrev Off (S : Finset Site) (N : ℕ) := {p : Tag S N × Tag S N // p.1 ≠ p.2}

noncomputable def labelledTerm (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (β : ℝ)
    (x : Mob N) (p : Off S N) :=
  if atTag ℓ x p.val.1 ∈ outside P G Q β x
  then P.w (atTag ℓ x p.val.1 - atTag ℓ x p.val.2) else 0

noncomputable def exterior (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (β : ℝ)
    (S : Finset Site) (x : Mob N) :=
  (∑' p : Off S N, labelledTerm P G Q β x p) +
  ∫ z, if z ∈ outside P G Q β x then (∑' i : Tag S N, G.F (z - atTag ℓ x i)) ^ 2 else 0

theorem exterior_measurable (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (β : ℝ) (S : Finset Site) :
    Measurable (exterior P G Q β S (N := N)) := by
  have h1 : Measurable (fun x : Mob N => ∑' p : Off S N, labelledTerm P G Q β x p) := by
    refine Measurable.tsum fun p => Measurable.ite
      (meas_outside measurable_id (tag_cont ℓ p.val.1).measurable P G Q β) ?_ measurable_const
    exact (w_meas P).comp ((tag_cont _ _).measurable.sub (tag_cont _ _).measurable)
  have h2 : Measurable (fun a : Mob N × Plane => if a.2 ∈ outside P G Q β a.1 then
      (∑' i : Tag S N, G.F (a.2 - atTag ℓ a.1 i)) ^ 2 else 0) := by
    refine Measurable.ite (meas_outside measurable_fst measurable_snd P G Q β)
      (Measurable.pow_const (Measurable.tsum fun i => ?_) _) measurable_const
    exact G.continuous_F.measurable.comp (measurable_snd.sub ((tag_cont _ _).measurable.comp measurable_fst))
  exact h1.add (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private noncomputable def bondEquiv {x : Mob N} (hi : Function.Injective (atTag (S := S) ℓ x)) :
    Off S N ≃ Bonds (frY ℓ S x) := by
  let f : Off S N → Bonds (frY ℓ S x) := fun p =>
    ⟨(atTag ℓ x p.val.1,atTag ℓ x p.val.2),⟨_,rfl⟩,⟨_,rfl⟩,hi.ne p.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have he := congrArg (fun p : Bonds (frY ℓ S x) => p.val) h
    exact Subtype.ext (Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he)))
  · intro p
    obtain ⟨⟨i,h1⟩,⟨j,h2⟩,hne⟩ := p.property
    exact ⟨⟨(i,j),fun h => hne (h1.symm.trans ((congrArg (atTag (S := S) ℓ x) h).trans h2))⟩,
      Subtype.ext (Prod.ext h1 h2)⟩

theorem exterior_eq (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (β : ℝ)
    (x : Mob N) (hi : Function.Injective (atTag (S := S) ℓ x)) :
    exterior P G Q β S x = energy P G (frY ℓ S x) (outside P G Q β x) := by
  refine congrArg₂ (· + ·) ((bondEquiv hi).tsum_eq (pairTerm P _ _)) ?_
  have hd : MeasurableSet (outside P G Q β x) := (interiors_compact _ _ _).measurableSet.compl
  rw [← integral_indicator hd]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ outside P G Q β x
  · rw [indicator_of_mem hz,ite_eq_left hz]
    exact congrArg (· ^ 2) ((Equiv.ofInjective _ hi).tsum_eq
      (fun p : frY ℓ S x => G.F (z - p.val)))
  · rw [indicator_of_notMem hz,ite_eq_right hz]

end LJ.Low.Index
