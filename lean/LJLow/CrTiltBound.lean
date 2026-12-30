import LJLow.CrTilt

/-! # Proposition 11.3, step 3, from the tilted partition estimate -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair
variable {m n ℓ β γ : ℝ} {S : Finset Site} {G : Ker}

local notation "U" => (frozenEnergy m n ℓ S (ι := Fin S.card))
local notation "Λ" => (voronoiUnion ℓ S)
local notation "D" => (confs Λ S.card)
local notation "avg" => (mean β Λ U)

/-- Partition function with the reward from equation (bad1). -/
noncomputable def tilt (P : SPair m n ℓ) (G : Ker) (Q : Finset Plane) (β : ℝ) (S : Finset Site) :=
  (S.card.factorial : ℝ)⁻¹ * ∫ x in confs (voronoiUnion ℓ S) S.card,
    Real.exp (-β * (frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S) + β/4 * exterior P G Q β S x)

lemma tilt_eq (P : SPair m n ℓ) (E : FrozenLaw m n ℓ β S S.card) (G : Ker) (Q : Finset Plane) :
    tilt P G Q β S = Real.exp (LZ Λ U (crystalEnergy m n ℓ S) β) *
    avg (fun x => Real.exp (β/4 * exterior P G Q β S x)) := by
  have hz := E.ens.integral_pos E.hb.le
  have hp : 0 < partition β Λ U := by unfold partition; positivity
  have he : ∀ x : Mob S.card,
      Real.exp (-β * (U x - crystalEnergy m n ℓ S) + β/4 * exterior P G Q β S x) =
      Real.exp (β * crystalEnergy m n ℓ S) *
        (Real.exp (β/4 * exterior P G Q β S x) * Real.exp (-β * U x)) := fun x => by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold tilt LZ mean
  simp_rw [he]
  rw [integral_const_mul, Real.exp_add, Real.exp_log hp]
  unfold partition
  field_simp
  simp only [neg_mul] at hz
  rw [mul_div_cancel_right₀ _ hz.ne']

lemma exterior_of_tilt (P : SPair m n ℓ) (E : FrozenLaw m n ℓ β S S.card)
    (hg : P.K.Minorant G γ) (Q : Finset Plane) {a b : ℝ}
    (hl : -b ≤ LZ Λ U (crystalEnergy m n ℓ S) β + S.card * Real.log β + S.card * harmConst m n ℓ)
    (hu : tilt P G Q β S ≤ Real.exp (-S.card * Real.log β - S.card * harmConst m n ℓ + a)) :
    β * avg (exterior P G Q β S) ≤ 4 * (a+b) := by
  refine exterior_jensen P E hg Q ?_
  rw [tilt_eq P E] at hu
  apply le_of_mul_le_mul_left _ (Real.exp_pos (LZ Λ U (crystalEnergy m n ℓ S) β))
  rw [← Real.exp_add]
  exact hu.trans (Real.exp_le_exp.mpr (by linarith))

/-- Deterministic conditions on the square family. -/
structure Boxes (ℓ β : ℝ) (S : Finset Site) (Q : Finset Plane) : Prop where
  disjoint : (Q : Set Plane).PairwiseDisjoint fun q => Sq q (side ℓ β)
  size : (Q.card : ℝ) * (rhoL ℓ * side ℓ β ^ 2) ≤ S.card
  away : ∀ q ∈ Q, ∀ z ∈ Sq q (side ℓ β), ∀ p ∉ S, 4 * ℓ ≤ ‖z - triPoint ℓ p‖

/-- Remaining upper-bound input for Proposition 11.3. The tolerance
allows choosing the energy index before choosing β. -/
def TiltUpper (P : SPair m n ℓ) (G : ℕ → Ker) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧
  ∀ S : Finset Site, S.Nonempty → ∃ Q : Finset Plane, Boxes ℓ β S Q ∧
    tilt P (G i) Q β S ≤ Real.exp (-S.card * Real.log β - S.card * harmConst m n ℓ +
      (ε * S.card + C * (boundary ℓ r S).card))

theorem exterior_mean (P : SPair m n ℓ) {G : ℕ → Ker} (H : P.K.RootSequence G)
    (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n) (hu : TiltUpper P G)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧
    ∀ S : Finset Site, S.Nonempty → ∃ Q : Finset Plane, Boxes ℓ β S Q ∧
      β * mean β (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S) (exterior P (G i) Q β S) ≤
        ε * S.card + C * (boundary ℓ r S).card := by
  have h8 : 0 < ε/8 := by positivity
  obtain ⟨b,hb,h⟩ := frozen_abs hn hm hl ha h8
  filter_upwards [hu _ h8] with i hi
  filter_upwards [hi,eventually_ge_atTop b] with β hv hβ
  obtain ⟨r,C,hC,h1⟩ := hv
  obtain ⟨s,K,hK,h2⟩ := h _ hβ
  refine ⟨max r s,4*(C+K),by positivity,fun S hS => ?_⟩
  obtain ⟨Q,hQ,h3⟩ := h1 S hS
  have h4 := (abs_le.mp (h2 S hS _ (frozenBox_voronoi hl S))).1
  rw [← boundary_eq] at h4
  refine ⟨Q,hQ,(exterior_of_tilt P (frozenLaw hn hm hl ha (hb.trans_le hβ) hS)
    (H.minor i) Q h4 h3).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (boundary_mono ℓ (le_max_left r s) S) hC,
    mul_le_mul_of_nonneg_left (boundary_mono ℓ (le_max_right r s) S) hK]

end LJ.Low.Index
