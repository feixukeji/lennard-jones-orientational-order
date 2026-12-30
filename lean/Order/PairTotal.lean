import Order.PairWork
import Order.PairCharge

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q R T K : ℝ} (G : Net b p y l q)
    {V : Finset Lattice}

def fourthSum (V : Finset Lattice) := ∑ v ∈ V, (‖pt v‖^4)⁻¹

lemma fourthSum_nn (V : Finset Lattice) : 0 ≤ fourthSum V := sum_nonneg fun _ _ => by positivity

def weigh (R : ℝ) (V : Finset Lattice) (f : Lattice → G.Sites → ℝ) :=
  ∑ v ∈ V, (‖pt v‖^8)⁻¹ * ∑ s ∈ G.pairRoots R v, f v s

def routedCost (θ : G.Angles) (R : ℝ) (V : Finset Lattice) (z : InputVec b) :=
  G.weigh R V fun v s => G.pairSize θ s v z

def routedTilt (θ : G.Angles) (R : ℝ) (V : Finset Lattice) (z : InputVec b) :=
  G.weigh R V fun v s => ‖G.shiftRead θ s z v‖^2

def routedChange (a : Params) (θ : G.Angles) (R : ℝ) (V : Finset Lattice) (z : InputVec b) :=
  ∑ v ∈ V, ∑ s ∈ G.pairRoots R v, G.pairChange a θ s v z

def routedDrift (a : Params) (θ : G.Angles) (R : ℝ) (V : Finset Lattice) (z : InputVec b) :=
  ∑ v ∈ V, ∑ s ∈ G.pairRoots R v, G.pairDrift a θ s v z

def routedScore {a : Params} (G : Net b p y l a.analytic) (θ : G.Angles) (R : ℝ)
    (V : Finset Lattice) (z : InputVec b) : InputVec b →L[ℝ] ℝ :=
  ∑ v ∈ V, ∑ s ∈ G.pairRoots R v, G.pairScore θ s v z

lemma weigh_nn (R : ℝ) (V : Finset Lattice) {f : Lattice → G.Sites → ℝ}
    (hn : ∀ v s, 0 ≤ f v s) : 0 ≤ G.weigh R V f :=
  sum_nonneg fun v _ => mul_nonneg (by positivity) (sum_nonneg fun s _ => hn v s)

lemma weigh_cost (hl : 0 < l) (hi : l ≤ 1) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (θ : G.Angles) (R : ℝ) (nz : 0 ∉ V) :
    G.weigh R V (fun v s => G.pairCharge θ s v) ≤
      1000000000 * fourthSum V * (G.rotationCost θ + b.fixed) := by
  rw [weigh,fourthSum,mul_sum,sum_mul]
  refine sum_le_sum fun v hv => ?_
  have ne := ne_of_mem_of_not_mem hv nz
  have pos : 0 < ‖pt v‖ := zero_lt_one.trans_le (Mod.tri_le ne 1)
  have h := G.charge_offset hl hi hq tc card fixed pin θ ne (G.pairRoots R v)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (‖pt v‖^8)⁻¹)).trans_eq
    (by field_simp)

lemma weigh_gradient (nz : 0 ∉ V) (R : ℝ) (phys : Bool) (u : b.Space) :
    G.weigh R V (fun v s => ‖G.diff phys u s v‖^2) ≤ 4*fourthSum V*G.gradient phys u := by
  rw [weigh,fourthSum,mul_sum,sum_mul]
  refine sum_le_sum fun v hv => ?_
  have len : 1 ≤ ‖pt v‖ := Mod.tri_le (ne_of_mem_of_not_mem hv nz) 1
  have pos := zero_lt_one.trans_le len
  have total := (sum_le_sum_of_subset_of_nonneg (subset_univ (G.pairRoots R v))
    (f := fun s => ‖G.diff phys u s v‖^2) (fun _ _ _ => sq_nonneg _)).trans
      (G.route_energy phys u v)
  have size : 2*(hex v:ℝ)^2 ≤ 4*‖pt v‖^4 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) (route_length v) 2,
      pow_le_pow_right₀ len (by decide : 2 ≤ (4:ℕ)),sq_nonneg ‖pt v‖]
  refine (mul_le_mul_of_nonneg_left (total.trans (mul_le_mul_of_nonneg_right size
    (G.gradient_nn _ _))) (by positivity : 0 ≤ (‖pt v‖^8)⁻¹)).trans_eq ?_
  field_simp

lemma weigh_dual (nz : 0 ∉ V) (R : ℝ) (phys : Bool) (u : b.Space) (_hk : 0 < K)
    (f g : Lattice → G.Sites → ℝ) (hn : ∀ v s, 0 ≤ g v s)
    (bound : ∀ v ∈ V, ∀ s ∈ G.pairRoots R v,
      |f v s| ≤ K/‖pt v‖^8 * √(g v s) * ‖G.diff phys u s v‖) :
    (∑ v ∈ V, ∑ s ∈ G.pairRoots R v, f v s)^2 ≤
      G.weigh R V g * (4*K^2*fourthSum V * G.gradient phys u) := by
  have cost := joint_sum_sq V (G.pairRoots R) f g
    (fun v s => K * ‖G.diff phys u s v‖) (fun v => (‖pt v‖^8)⁻¹)
    (fun _ _ => by positivity) (fun v _ s _ => hn v s)
    (fun v hv s hs => (bound v hv s hs).trans_eq (by ring))
  apply cost.trans
  refine mul_le_mul_of_nonneg_left ?_ (G.weigh_nn R V hn)
  have pay := mul_le_mul_of_nonneg_left (G.weigh_gradient nz R phys u) (sq_nonneg K)
  refine le_trans (le_of_eq ?_) (pay.trans_eq (by ring))
  rw [weigh,mul_sum]
  exact sum_congr rfl fun v _ => by
    rw [mul_left_comm (K^2)]
    simp only [mul_pow,← mul_sum]

lemma routed_eq (big : R ≤ T/(2*l)) (a : Params) (θ : G.Angles) :
    energyDelta (G.toFrames θ) (G.routedPairs false a R (G.farList R T))
      (G.routedPairs true a R (G.farList R T)) =
    fun z => -(G.routedChange a θ R (offsets (T/(2*l))) z)/12 := by
  funext z
  have left := G.pairs_sum big a 0 (fun _ => ⟨∅,fun _ _ => 0,fun _ _ => 0⟩) z
  simp only [pairs,Bool.false_eq_true,↓reduceIte,add_zero] at left
  rw [energyDelta,left,G.routed_sum big,← sum_div,← sum_div]
  simp only [routedChange,pairChange,sum_sub_distrib]
  ring

end Orient.Vib.Pinned.Net
