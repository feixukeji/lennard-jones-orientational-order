import Order.WallOrder

/-! The smooth mass, linear tilt and retained wall terms for the
physical comparison. The deletion set consists of indexed tests. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {m : ℕ} {I : Finset (TestIndex b m)} {a : Params}
    {L : List (b.Space → ℝ≥0∞)} {Q : Measure b.Space}

def fromGraph (A : Frames b) (hb : 0 < a.b) (hβ : 0 < a.β)
    (hy : y = ∫ z, z ∂Q) (e : Fin L.length ≃ ↥I)
    (matchFee : ∀ i, L.get i = G.physicalFee a (e i).val) : WallList b L A a.β Q :=
  fun i => ⟨G.wallBase A a (e i).val,G.physicalOp A a (e i).val,fun x =>
    (congrFun (matchFee i) x).trans (G.physical_eval A hb hβ _ Q hy x)⟩

def physicalEnergy (F : b.Space → ℝ) (A : Frames b) (a : Params)
    (k : ℕ) (J : Finset (TestIndex b m)) (x : InputVec b) :=
  F (axesBack A x) + ∑ i ∈ J, (G.movingTest A a k i).charge x

def physicalSystem (F : b.Space → ℝ) (A : Frames b) (a : Params)
    (k : ℕ) (J : Finset (TestIndex b m)) (t : ℝ) (h : InputVec b) :
    Physical (b.free*2) where
  smooth := massive (F ∘ axesBack A) t
  tilt := innerSL ℝ h
  count := J.card
  wall := fun i => G.movingTest A a k (J.equivFin.symm i).val

lemma retained_sum (J : Finset (TestIndex b m)) (f : TestIndex b m → ℝ) :
    ∑ i : Fin J.card, f (J.equivFin.symm i).val = ∑ j ∈ J, f j := by
  rw [← sum_attach J,attach_eq_univ]
  exact Equiv.sum_comp J.equivFin.symm (fun i => f i.val)

lemma total_energy (F : b.Space → ℝ) (A : Frames b) (a : Params) (k : ℕ)
    (J : Finset (TestIndex b m)) (t : ℝ) (h : InputVec b) :
    (G.physicalSystem F A a k J t h).total = massive (G.physicalEnergy F A a k J) t := by
  funext x
  unfold Physical.total physicalSystem massive physicalEnergy
  dsimp only [Function.comp_apply]
  rw [retained_sum J (fun i => (G.movingTest A a k i).charge x)]
  ring

def omitTests (e : Fin L.length ≃ ↥I) (skip : Finset (Fin L.length)) :=
  skip.image fun i => (e i).val

lemma omit_spec (e : Fin L.length ≃ ↥I) (skip : Finset (Fin L.length)) :
    omitTests e skip ⊆ I ∧ (omitTests e skip).card = skip.card ∧
      (skipᶜ.image fun i => (e i).val) = I \ omitTests e skip := by
  have inj : Function.Injective fun i => (e i).val :=
    Subtype.val_injective.comp e.injective
  refine ⟨image_subset_iff.mpr fun i _ => (e i).property,card_image_of_injective _ inj,?_⟩
  ext j
  constructor
  · rintro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine mem_sdiff.mpr ⟨(e i).property,?_⟩
    intro h
    obtain ⟨k,hk,eq⟩ := mem_image.mp h
    exact (mem_compl.mp hi) (inj eq ▸ hk)
  intro h
  obtain ⟨hj,out⟩ := mem_sdiff.mp h
  obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
  have eq : (e i).val = j := congrArg Subtype.val hi
  exact mem_image.mpr ⟨i,mem_compl.mpr (fun m => out (mem_image.mpr ⟨_,m,eq⟩)),eq⟩

lemma regularized_eq (F : b.Space → ℝ) (A : Frames b) (hb : 0 < a.b) (hβ : 0 < a.β)
    (hy : y = ∫ z, z ∂Q) (e : Fin L.length ≃ ↥I)
    (matchFee : ∀ i, L.get i = G.physicalFee a (e i).val)
    (skip : Finset (Fin L.length)) (k : ℕ) :
    regularized F (G.fromGraph A hb hβ hy e matchFee) skip k =
      G.physicalEnergy F A a k (I \ omitTests e skip) := by
  funext x
  have inj : Function.Injective fun i => (e i).val :=
    Subtype.val_injective.comp e.injective
  rw [regularized,bill_sum_eq,physicalEnergy,← (omit_spec e skip).2.2,sum_image inj.injOn]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ =>
    (charge_eq (G.fromGraph A hb hβ hy e matchFee) k i (G.operator a (e i).val) x).symm)

end Orient.Vib.Pinned.Net
