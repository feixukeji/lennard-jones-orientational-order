import Order.JetSites
import Order.WeightJets
import Order.PrelimJets
import Order.LocalHJets
import Order.CrossJets

/-! Split the incoming densities into cutoff factors and the exponential
of a smooth function. The preliminary denominator is bounded below by one. -/
noncomputable section
open LJ Set Real Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j d e : ℕ} {p : Period} {z : Plane}
  {C A X : Cloud} {f : Patch} {R : ℝ} {g h : Fun}

lemma reciprocal_cut (hr : 2 ≤ R) (b : Bound X 8 g (R^d)) (nn : ∀ u, 0 ≤ g u) :
    RelativeCut X R (invDegree (d+1) 8) (fun u => (1+g u)⁻¹) := by
  have r : 1 ≤ R := by linarith
  let F := fun u => 1+g u
  have lower (u) : 1 ≤ F u := le_add_of_nonneg_right (nn u)
  have pos := fun u => zero_lt_one.trans_le (lower u)
  have one : Bound X 8 (fun _ => 1) (R^d) :=
    (fixed_bound X 1 8).weaken (by rw [abs_one]; exact one_le_pow₀ r)
  have den : Bound X 8 F (R^(d+1)*F id) :=
    (one.add b).weaken ((Exit.add_power hr d).trans
      (le_mul_of_one_le_right (by positivity) (lower id)))
  have np := (inv_pos.mpr (pos id)).le
  refine ⟨⟨np,inv_le_one_of_one_le₀ (lower id)⟩,
    (inverse hr (pos id) (.of_forall fun u => (pos u).ne') den).weaken
      (mul_le_mul_of_nonneg_right ?_ np)⟩
  exact le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (le_max_left _ _)))

lemma old_jets (hr : 2 ≤ (a.R j:ℝ)) (hη : 0 < a.η)
    (h : weightJets a U j d p) (pre : preliminaryJets a U j e p)
    (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A) (dom : ∀ x ∈ C ∪ A, x.1 ∈ p.domain)
    (z : Plane) (f : (run a U).labels j C) (X : Cloud) :
    let r := run a U
    RelativeCut X (a.R j) (8+d+invDegree (e+1) 8)
      (fun u => r.old j p (moved r j p z C f.val u) A) := by
  intro r
  let G : Fun := fun u => r.prelim j p z (Run.move p u C ∪ A)
  have near : ∀ᶠ u in 𝓝 (id : Map), Here X u 8 G ((a.R j:ℝ)^e) :=
    mixed_here (F := r.prelim j p z) hη sep dis
      (fun _ hx => dom _ (Finset.mem_union_right _ hx)) (pre j le_rfl z)
  have b := bound_of_here (near.mono fun _ hu => ⟨_,hu⟩) near.self_of_nhds
  have inv := reciprocal_cut hr b fun _ => prelim_nonneg a r.spacing j p z _
  exact ((h z C A sep dis dom f true false X).mul hr inv).congr
    (.of_forall fun _ => (div_eq_mul_inv ..).symm)

def mask (r : Run) (j : ℕ) (p : Period) (z : Plane) (C A : Cloud) (f : Patch) : Fun :=
  fun u => r.crossFactor p (Run.move p u C) A *
    r.bits j p (Run.move p u C ∪ A) (A ∪ r.retained j p (moved r j p z C f u))

def chemical (r : Run) (j : ℕ) (p : Period) (C A : Cloud) : Fun :=
  fun u => r.chem j p (Run.move p u C ∪ A) - r.chem j p (Run.move p u C)

lemma gamma_eq (hη : 0 < a.η) (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain) (U : Correction) (j : ℕ) (z : Plane) (f : Patch) :
    let r := run a U
    ∀ᶠ u in 𝓝 (id : Map), r.gamma j p (moved r j p z C f u) A =
      mask r j p z C A f u * exp (chemical r j p C A u) := by
  intro r
  filter_upwards [mixed_near hη sep dis dom] with u hu
  let ν := moved r j p z C f u
  have ok : separated p r.a.η (ν.2.1 ∪ A) ∧ Disjoint ν.2.1 A := hu.2
  change r.gamma _ _ ν _ = _
  rw [Run.gamma]
  rw [ite_eq_left ok]
  exact (mul_assoc ..).trans (mul_comm ..)

theorem masks (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ (z : Plane) (C A : Cloud),
    separated p a.η (C ∪ A) → Disjoint C A → (∀ x ∈ C ∪ A, x.1 ∈ p.domain) →
    ∀ f ∈ labels a j C, (A ∪ retained a j p (z,C,f)).card ≤ (a.R j)^3 → ∀ X : Cloud,
      RelativeCut X (a.R j) d (mask (run a U) j p z C A f) := by
  obtain ⟨d,cross⟩ := cross_jets w
  obtain ⟨e,bits⟩ := bit_jets w
  refine ⟨8+d+e,?_⟩
  filter_upwards [cross,bits] with a cr bt
  intro n v cold U j sp p hp z C A hs dis dom f hf card X
  have hr : 2 ≤ (a.R j:ℝ) := (show 2 ≤ a.β by linarith [n.big,n.cold]).trans (radius_ge n j)
  exact (cr n v cold U j p hp C A hs dis dom
    ((Finset.card_le_card Finset.subset_union_left).trans card) X).mul hr
    (bt n v cold U j sp p hp z C A hs dis dom f hf card X)

lemma Bound.raise (b : Bound X 8 g (R^d)) (hr : 1 ≤ R) (le : d ≤ e) :
    Bound X 8 g (R^e) := b.weaken (pow_le_pow_right₀ hr le)

lemma Bound.add_pow (b : Bound X 8 g (R^d)) (hr : 2 ≤ R) (a : Bound X 8 h (R^e)) :
    Bound X 8 (fun u => g u+h u) (R^(max d e+1)) := by
  have one : 1 ≤ R := by linarith
  exact ((b.raise one (le_max_left d e)).add (a.raise one (le_max_right d e))).weaken
    (Exit.add_power hr _)

lemma Bound.sub_pow (b : Bound X 8 g (R^d)) (hr : 2 ≤ R) (a : Bound X 8 h (R^e)) :
    Bound X 8 (fun u => g u-h u) (R^(max d e+1)) := by
  simp only [sub_eq_add_neg]
  exact b.add_pow hr a.neg

def densityEstimate (X : Cloud) (R : ℝ) (d : ℕ) (g : Fun) :=
  Bound X 8 g (loss R d |g id| * |g id|)

lemma densityEstimate.raise (b : densityEstimate X R d g) (hr : 1 ≤ R) (le : d ≤ e) :
    densityEstimate X R e g :=
  Bound.weaken b (mul_le_mul_of_nonneg_right (loss_index hr le _) (abs_nonneg _))

lemma densityEstimate.congr (b : densityEstimate X R d g) (eq : g =ᶠ[𝓝 (id : Map)] h) :
    densityEstimate X R d h := by
  unfold densityEstimate
  rw [← eq.eq_of_nhds]
  exact Bound.congr b eq

theorem density_product (d e : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (X : Cloud) (g h f : Fun), RelativeCut X R d g → Bound X 8 h (R^e) →
      (∀ᶠ u in 𝓝 (id : Map), g u*exp (h u) = f u) → densityEstimate X R D f := by
  obtain ⟨D,h⟩ := exponential_product d e
  exact ⟨D,h.mono fun _ intro' X g h f a b eq => densityEstimate.congr (intro' X g h a b) eq⟩

end Orient.Swap.Jet
