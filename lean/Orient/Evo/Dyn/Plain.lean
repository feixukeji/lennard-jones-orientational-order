import Orient.Evo.Dyn.Marked
import Orient.Evo.Forget

/-! Passing from ordered formulae to tests on the central part of a locally
finite configuration, without choosing a measurable order. -/
noncomputable section
open LJ LJ.Local LJ.Exp Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

variable {α : Type} [MeasurableSpace α] {S : α → Config} {p : Period}

lemma central_size (hs : Measurable S) : Measurable fun a => (p.central (S a)).ncard := by
  have h := Config.measurable_meas_set hs (B := fun _ => p.domain)
    (measurable_snd p.domain_measurable)
  have e (a) : ⌊((S a).meas p.domain).toReal⌋₊ = (p.central (S a)).ncard := by
    rw [Config.meas_apply _ p.domain_measurable,inter_comm]
    change ⌊(Measure.count (p.central (S a))).toReal⌋₊ = _
    rw [Measure.count_apply_finite _
      (p.central_finite _),ENNReal.toReal_natCast,Nat.floor_natCast,ncard_eq_toFinset_card _
        (p.central_finite _)]
  exact (funext e) ▸ h.ennreal_toReal.nat_floor

lemma inj_meas (n : ℕ) : MeasurableSet {x : Fin n → Plane | Function.Injective x} := by
  have e : {x : Fin n → Plane | Function.Injective x} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | x i = x j}ᶜ := by
    ext x
    simp only [mem_iInter,mem_compl_iff,mem_ofPred_eq,Function.Injective]
    exact ⟨fun h i j n e => n (h e),fun h i j e => Classical.byContradiction fun n => h i j n e⟩
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (measurableSet_eq_fun
      (measurable_pi_apply i) (measurable_pi_apply j)).compl

def Cover (p : Period) (S : Config) {n : ℕ} (x : Fin n → Plane) :=
  (∀ i, x i ∈ p.domain) ∧ Function.Injective x ∧ (p.central S).ncard = n

lemma cover_meas (hs : Measurable S) (n : ℕ) :
    MeasurableSet {z : α × (Fin n → Plane) | Cover p (S z.1) z.2} :=
  (measurable_snd (show MeasurableSet {x : Fin n → Plane | ∀ i, x i ∈ p.domain} by
    simpa only [show {x : Fin n → Plane | ∀ i, x i ∈ p.domain} = lb (Fin n) p.domain
      from Set.ext fun _ => mem_lb.symm] using measurableSet_lb (Fin n) p.domain_measurable)).inter
    ((measurable_snd (inj_meas n)).inter
      (measurableSet_eq_fun ((central_size (p := p) hs).comp measurable_fst) measurable_const))

lemma exists_cover (p : Period) (S : Config) : ∃ n, ∃ x : Fin n → Plane,
    (∀ i, x i ∈ S.val) ∧ Cover p S x := by
  let _ := (p.central_finite S).fintype
  let e := (Fintype.equivFin (p.central S)).symm
  exact ⟨_,fun i => (e i).val,fun i => (e i).property.1,fun i => (e i).property.2,
    Subtype.val_injective.comp e.injective,by rw [ncard_eq_toFinset_card']; simp⟩

lemma plain_eq {n : ℕ} {S : Config} {x : Fin n → Plane}
    (hx : ∀ i, x i ∈ S.val) (h : Cover p S x) : plain S p = bare x := by
  have eq : range x = p.central S := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (p.central_finite S)
    · rintro _ ⟨i,rfl⟩
      exact ⟨hx i,h.1 i⟩
    rw [h.2.2,Set.ncard_range_of_injective h.2.1,Nat.card_fin]
  ext ⟨t,c⟩
  rw [plain_mem,← eq]
  simp [bare,eq_comm]

lemma plain_cf {n : ℕ} {x : Fin n → Plane} (hx : Function.Injective x) (m : ∀ i, x i ∈ p.domain) :
    plain (cf x) p = bare x := by
  refine plain_eq (fun i => ⟨i,rfl⟩) ⟨m,hx,?_⟩
  have e : p.central (cf x) = range x :=
    inter_eq_left.mpr fun _ ⟨i,d⟩ => d ▸ m i
  rw [e,Set.ncard_range_of_injective hx,Nat.card_fin]

theorem measurable_plain {β : Type} [MeasurableSpace β] (hs : Measurable S)
    (f : α → Cloud → β)
    (h : ∀ n, Measurable fun z : α × (Fin n → Plane) => f z.1 (bare z.2)) :
    Measurable fun a => f a (plain (S a) p) := by
  intro B hB
  have e : (fun a => f a (plain (S a) p)) ⁻¹' B =
      ⋃ n, {a | ∃ x : Fin n → Plane, (∀ i, x i ∈ (S a).val) ∧
        (Cover p (S a) x ∧ f a (bare x) ∈ B)} := by
    ext a
    rw [mem_preimage,mem_iUnion]
    constructor
    · intro t
      obtain ⟨n,x,hx,d⟩ := exists_cover p (S a)
      exact ⟨n,x,hx,d,by rwa [← plain_eq hx d]⟩
    rintro ⟨n,x,hx,d,t⟩
    rwa [plain_eq hx d]
  rw [e]
  exact MeasurableSet.iUnion fun n => exists_tuple hs
    ((cover_meas (p := p) hs n).inter (h n hB))

end Orient.Evo.Dyn
