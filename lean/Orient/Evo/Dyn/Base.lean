import Orient.Evo.Dyn.Thin

noncomputable section
open LJ LJ.Local LJ.Exp Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {n : ℕ}

def thinAt (r : Run) (p : Period) (x : Fin n → Plane) :=
  let a := r.a
  ENNReal.ofReal (Real.exp (a.β * (a.μ*n - energyAt p a.w.m a.w.n x)) *
    Real.exp (safeU p a.η (r.U 0) x) * hardAt p a.η x)

lemma thin_formula (η : 0 < r.a.η) {S : Config} {x : Fin n → Plane}
    (hx : ∀ i, x i ∈ S.val) (h : Cover p S x) : thinWeight r p S = thinAt r p x := by
  have e : p.central S = range x := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (p.central_finite S)
    · rintro _ ⟨i,rfl⟩
      exact ⟨hx i,h.1 i⟩
    rw [h.2.2,Set.ncard_range_of_injective h.2.1,Nat.card_fin]
  unfold thinAt
  dsimp only
  rw [thinWeight,plain_eq hx h,Period.weight,h.2.2,energy_eq h.2.1 e,
    ← bare_hard p _ h.2.1]
  by_cases s : separated p r.a.η (bare x)
  · have v : x ∈ Safe p r.a.η n := by
      intro i j ne
      exact s (x i,∅) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (x j,∅) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (fun t => ne (h.2.1 (congrArg Prod.fst t)))
    simp only [safeU,indicator_of_mem v,sector,rep,fun i => p.wrap_of_mem (h.1 i),bare]
  rw [hard_zero η s,mul_zero,mul_zero]

lemma thin_measurable (s : Schedule r 0 p) (hu : r.a.Thin (r.U 0)) : Measurable (thinWeight r p) := by
  have m (n : ℕ) : Measurable (thinAt (n := n) r p) := by
    have u := safeU_measurable hu.1.1 (show r.a.Linit ≤ p.L from s.minL 0 le_rfl) n
    have e := energy_measurable p r.a.w.m r.a.w.n n
    have t := hard_measurable p r.a.η n
    unfold thinAt
    dsimp only
    fun_prop
  intro B hB
  have e : thinWeight r p ⁻¹' B =
      ⋃ n, {S : Config | ∃ x : Fin n → Plane, (∀ i, x i ∈ S.val) ∧
        (Cover p S x ∧ thinAt r p x ∈ B)} := by
    ext S
    rw [mem_preimage,mem_iUnion]
    constructor
    · intro t
      obtain ⟨n,x,hx,h⟩ := exists_cover p S
      exact ⟨n,x,hx,h,by rwa [← thin_formula s.η hx h]⟩
    rintro ⟨n,x,hx,h,t⟩
    rwa [thin_formula s.η hx h]
  rw [e]
  exact MeasurableSet.iUnion fun n => exists_tuple (c := id) measurable_id
    ((cover_meas (p := p) measurable_id n).inter (measurable_snd (m n hB)))

lemma initial_evaluation (s : Schedule r 0 p) (hu : r.a.Thin (r.U 0)) {f : Cloud → ℝ≥0∞}
    (hf : ∀ n : ℕ, Measurable fun x : Fin n → Plane => install r p 0 (liftTest f) (bare x) 0) :
    expected r 0 p (liftTest f) = (gasMass r p)⁻¹ * eval r 0 p f :=
  initial_density s hu (thin_measurable s hu) (measurable_plain (S := id) measurable_id
    (fun _ X => install r p 0 (liftTest f) X 0) (fun n => (hf n).comp measurable_snd))

end Orient.Evo.Dyn
