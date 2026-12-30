import Order.ActionMeasureIntegral

noncomputable section
open LJ Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete Swap.Jet

namespace ActionMeasure
variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {t M : ℝ} {w : Cloud → ℝ}

-- Both index sets are finite, but the label type depends on the deleted cloud.
lemma integral_mass_sum {ι : Type} {κ : ι → Type} (s : Finset ι) (finite : ∀ i, Finite (κ i))
    (F : ∀ i, κ i → Plane → ℝ≥0∞)
    (fin : ∀ z ∈ p.domain, ∀ i ∈ s, ∀ k, F i k z ≠ ⊤)
    (int : ∀ i ∈ s, ∀ k, IntegrableOn (fun z => (F i k z).toReal) p.domain) :
    (∫ z in p.domain, (∑ i ∈ s, ∑' k, F i k z).toReal) =
      ∑ i ∈ s, ∑' k, ∫ z in p.domain, (F i k z).toReal := by
  let : ∀ i, Fintype (κ i) := fun i => @Fintype.ofFinite _ (finite i)
  simp only [tsum_fintype]
  calc
    _ = ∫ z in p.domain, ∑ i ∈ s, ∑ k, (F i k z).toReal := by
      refine setIntegral_congr_fun p.domain_measurable fun z hz => ?_
      rw [ENNReal.toReal_sum (fun i hi => ENNReal.sum_ne_top.mpr fun k _ => fin z hz i hi k)]
      exact Finset.sum_congr rfl fun i hi => ENNReal.toReal_sum fun k _ => fin z hz i hi k
    _ = _ := by
      have m (i) (hi : i ∈ s) : Integrable (fun z => ∑ k, (F i k z).toReal)
          (volume.restrict p.domain) :=
        integrable_finsetSum _ fun k _ => int i hi k
      rw [integral_finsetSum s m]
      exact Finset.sum_congr rfl fun i hi => integral_finsetSum _ fun k _ => int i hi k

lemma empty_action (r : Run) (j : ℕ) (p : Period) (t : ℝ) (w : Cloud → ℝ) :
    action r j p t ∅ w = 0 := by
  have e (z) : weighted r j p z t ∅ w = 0 := by
    simp [weighted]
    exact fun g hg => (no_labels r.a j).false ⟨g,hg⟩ |>.elim
  simp [action,e]

lemma signed_invalid (hx : ¬r.sectorOK j p X) : signedAction r j p t w X = 0 :=
  ite_eq_right hx

lemma signed_eq (inflow : r.Inflow j) (hp : r.a.radius j ≤ p.L)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : ∀ Y, |w Y| ≤ M) (nn : ∀ Y, 0 ≤ w Y)
    (m : ∀ C D, r.sectorOK j p (C ∪ D) → Disjoint C D → ∀ f : r.labels j C,
      Measurable (actionTerm r j p t w C D f.val) ∧
      Integrable (actionTerm r j p t w C D f.val) (changes r j p)) (X : Cloud) :
    signedAction r j p t w X = action r j p t (if r.sectorOK j p X then X else ∅) w := by
  by_cases hx : r.sectorOK j p X
  · rw [signedAction,ite_eq_left hx,ite_eq_left hx,action]
    have ok (D) (hd : D ∈ X.powerset) : r.sectorOK j p (X \ D ∪ D) := by
      rwa [Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hd)]
    let F := fun D (f : r.labels j (X \ D)) => mass r j p t (r.U j) w (X \ D) D f.val
    have fin (z) (hz : z ∈ p.domain) (D) (hd : D ∈ X.powerset) (f : r.labels j (X \ D)) :
        F D f z ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (mass_bound inflow hp ht hz (ok D hd) Finset.sdiff_disjoint f
          ((abs_nonneg _).trans (hw ∅)) (fun Y => (le_abs_self _).trans (hw Y)))
    have terms (D) (hd : D ∈ X.powerset) (f : r.labels j (X \ D)) :=
      let h := m _ _ (ok D hd) Finset.sdiff_disjoint f
      term_integral h.1 h.2 nn
    have eq := integral_mass_sum X.powerset (fun D => labels_finite r j (X \ D)) F fin
      (fun D hd f => (terms D hd f).1)
    simp only [weighted_sum]
    rw [eq]
    exact congrArg (· / (r.a.R j : ℝ)^2) (Finset.sum_congr rfl fun D hd =>
      tsum_congr fun f => (terms D hd f).2)
  rw [signed_invalid hx,ite_eq_right hx,empty_action]

end ActionMeasure

local notation "changes" => ActionMeasure.changes

theorem action_measure {a : Params} {U : Correction} {j : ℕ} {p : Period}
    (v : a.Valid) (c : a.Cold) (hi : (run a U).Input j) (hr : 0 < a.R j)
    (ht : a.τ ≤ 1/100) (low : a.minL j ≤ p.L) (hp : a.radius j ≤ p.L)
    (inflow : (run a U).Inflow j) :
    let r := run a U
    (∀ V, solves r j V → (∀ t ∈ Icc (0:ℝ) 1, Dyn.RealBorel (Dyn.masked r j p (V t p))) →
      Centres r j p V) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ w : Cloud → ℝ, Dyn.RealBorel (Dyn.masked r j p w) →
      ∀ M, (∀ X, |w X| ≤ M) →
      (∀ C D, r.sectorOK j p (C ∪ D) → Disjoint C D → ∀ f : r.labels j C,
        Measurable (actionTerm r j p t w C D f.val) ∧
        Integrable (actionTerm r j p t w C D f.val) (changes r j p)) ∧
      ((∀ X, 0 ≤ w X) → ∀ X,
        signedAction r j p t w X = action r j p t (if r.sectorOK j p X then X else ∅) w)) := by
  intro r
  have data : ActionMeasure.Data a U j p := ⟨v,hi,hr,ht,low⟩
  refine ⟨data.centres c hp inflow,?_⟩
  intro t time w mw M hw
  have terms (C D) (hx : r.sectorOK j p (C ∪ D)) (hd : Disjoint C D) (f : r.labels j C) :
      Measurable (actionTerm r j p t w C D f.val) ∧
      Integrable (actionTerm r j p t w C D f.val) (changes r j p) := by
    have m := data.term_meas hx hd f mw t
    exact ⟨m,ActionMeasure.term_integrable inflow hp time hx hd f hw m⟩
  exact ⟨terms,fun nn => ActionMeasure.signed_eq inflow hp time hw nn terms⟩

end Orient.Evo
