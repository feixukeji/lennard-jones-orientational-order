import Order.WordMass
import Order.WordSizes
import Orient.Evo.Mass

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def wordTerm (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (u : List Bool) (X : Cloud) :=
  if r.admissible j p X ∧ word r γ j p X = u then ENNReal.ofReal (r.W j p X) else 0

def sectorMass (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (u : List Bool) (n : ℕ) :=
  (n.factorial:ℝ≥0∞)⁻¹ *
    ∫⁻ x : Fin n → Plane in Set.univ.pi (fun _ => p.domain),
      ∑ σ : Fin n → Fin (r.a.topBit j+1) → Bool,
        wordTerm r γ j p u (Fibre.cloud (fun i => (univ.filter (fun k => σ i k)).image Fin.val) x)

theorem word_partition {r : Run} {γ : ℝ} {j : ℕ} {p : Period}
    (he : 0 < r.a.η) (ref : r.reference j p)
    (meas : ∀ (n : ℕ) (τ : Fin n → Bits) (u : List Bool),
      Measurable fun x => wordTerm r γ j p u (Fibre.cloud τ x)) :
    r.Zbad j p ≤ ∑' u : List Bool, ∑' n : ℕ, sectorMass r γ j p u n := by
  have point (X : Cloud) (dom : ∀ z ∈ X, z.1 ∈ p.domain ∧ ∀ k ∈ z.2, k ≤ r.a.topBit j) :
      (if r.bad j p X then ENNReal.ofReal (r.W j p X) else 0) ≤
        ∑' u, wordTerm r γ j p u X := by
    split
    · rename_i bad
      by_cases pos : 0 < r.W j p X
      · have sep : separated p r.a.η X := by
          by_contra h
          rw [Run.W,Evo.hard_zero he h,mul_zero,zero_mul] at pos
          exact lt_irrefl _ pos
        have adm : r.admissible j p X := ⟨ref,bad,pos,dom,sep⟩
        refine le_trans ?_ (ENNReal.le_tsum (word r γ j p X))
        rw [wordTerm,ite_eq_left ⟨adm,rfl⟩]
      rw [ENNReal.ofReal_of_nonpos (le_of_not_gt pos)]
      exact bot_le
    · exact bot_le
  unfold Run.Zbad integrate
  conv_rhs => rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun n => ?_
  let τ (σ : Fin n → Fin (r.a.topBit j+1) → Bool) (i : Fin n) :=
    (univ.filter (fun k => σ i k)).image Fin.val
  let F (u : List Bool) (x : Fin n → Plane) :=
    ∑ σ, wordTerm r γ j p u (Fibre.cloud (τ σ) x)
  have mF (u) : Measurable (F u) := Finset.measurable_fun_sum _ fun σ _ => meas n (τ σ) u
  change _ ≤ ∑' u, (n.factorial:ℝ≥0∞)⁻¹ *
    ∫⁻ x in Set.univ.pi (fun _ => p.domain), F u x
  rw [ENNReal.tsum_mul_left,← lintegral_tsum (fun u => (mF u).aemeasurable)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ => p.domain_measurable) fun x hx => ?_
  unfold F
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_le_sum fun σ _ => point (Fibre.cloud (τ σ) x) ?_
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  refine ⟨hx i (Set.mem_univ i),fun k hk => ?_⟩
  obtain ⟨b,_,rfl⟩ := mem_image.mp hk
  exact Nat.le_of_lt_succ b.isLt

lemma sector_hit {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {n : ℕ} {u : List Bool}
    (mass : sectorMass r γ j p u n ≠ 0) :
    ∃ X, r.admissible j p X ∧ word r γ j p X = u ∧ X.card = n := by
  by_contra none
  apply mass
  unfold sectorMass
  refine mul_eq_zero_of_right _ ((lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero)
  filter_upwards [ae_restrict_of_ae (Local.ae_injective n)] with x inj
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [wordTerm,ite_eq_right ?_]
  intro h
  refine none ⟨_,h.1,h.2,?_⟩
  rw [Fibre.cloud,card_image_of_injective _ (fun _ _ e => inj (congrArg Prod.fst e)),
    card_univ,Fintype.card_fin]

end Orient.Rec
